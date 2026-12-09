/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Galois Automorphisms and Trace Identities over `Negacyclic R d`

Formalizes the negacyclic polynomial-ring automorphisms and Galois trace identities shared by
RLWE-based homomorphic encryption (BGV, BFV, CKKS) and ring-packing single-server PIR:

1. **Coefficient ring maps and negacyclic monomials** (`mapPoly`, `castPoly`, `negacyclicMonomial`,
   `negacyclicX`): computable polynomial-ring homomorphisms induced by coefficient maps and
   negacyclic powers `X^e mod (X^d + 1)` over any commutative ring `R`, together with the `ℓ_∞`
   isometry of monomial multiplication (`abs_negacyclicMonomial_mul_le`).
2. **Galois automorphisms** (`galoisAutomorph`): for any odd `k : ℕ`, the computable ring
   endomorphism `τ_k : Negacyclic R d →+* Negacyclic R d` sending `X ↦ X^k`, matching
   `AdjoinRoot.lift` along `Cslib.Crypto.negacyclicEquiv` (`negacyclicEquiv_galoisAutomorph`),
   satisfying composition (`galoisAutomorph_comp`) and—whenever `Nat.Coprime k d`—the exact
   signed-permutation coefficient formula (`coeffs_galoisAutomorph`) and `ℓ_∞` isometry
   (`abs_galoisAutomorph_le`).
3. **Power-of-two unit group and Galois trace**: for `d = 2 ^ m` (`1 ≤ m`), the explicit
   decomposition `Fin (d / 2) × Fin 2 ≃ (ZMod (2 * d))ˣ` via `⟨5⟩ × ⟨-1⟩`
   (`zmodTwoMulPowUnitsEquiv`, `zmod_twoMulPow_units_gen`), single-step half-trace cancellation
   (`halfTrace_cancel`, `halfTrace_cancel_of_support`), the full Galois trace identity
   `∑_{k odd < 2d} τ_k(p) = (d : R) • algebraMap R _ (p.coeffs 0)`
   (`sum_galoisAutomorph_eq_const`) over arbitrary commutative rings `R`, and its `⟨5⟩ × ⟨-1⟩`
   factored form (`sum_galoisAutomorph_five_neg_eq_const`).

## Scope

This module provides algebraic and deterministic `ℓ_∞`-norm building blocks over `Negacyclic R d`;
no primary-source theorem/section locators or `register_result` entries are claimed, and RLWE
encryption security (IND-CPA / Module-LWE reductions) belongs to scheme modules built on top of
this API.

## Main definitions

* `Cslib.Crypto.RLWE.mapPoly`, `Cslib.Crypto.RLWE.castPoly`: coefficientwise ring homomorphisms
  on `Negacyclic R d` and reduction modulo `q`.
* `Cslib.Crypto.RLWE.negacyclicMonomial`, `Cslib.Crypto.RLWE.negacyclicX`: negacyclic powers
  `X^e mod (X^d + 1)` and indeterminate `X`.
* `Cslib.Crypto.RLWE.galoisAutomorph`: computable Galois ring endomorphism `τ_k` for odd `k`.
* `Cslib.Crypto.RLWE.zmodTwoMulPowUnitsEquiv`: explicit equivalence
  `Fin (2 ^ m / 2) × Fin 2 ≃ (ZMod (2 * 2 ^ m))ˣ` for `1 ≤ m`.

## Main results

* `Cslib.Crypto.RLWE.abs_negacyclicMonomial_mul_le`: multiplication by `X^e` is an `ℓ_∞` isometry.
* `Cslib.Crypto.RLWE.galoisAutomorph_comp`, `Cslib.Crypto.RLWE.negacyclicEquiv_galoisAutomorph`:
  composition of `τ_k` and agreement with `AdjoinRoot.lift` along `Cslib.Crypto.negacyclicEquiv`.
* `Cslib.Crypto.RLWE.coeffs_galoisAutomorph`, `Cslib.Crypto.RLWE.coeffs_zero_galoisAutomorph`,
  `Cslib.Crypto.RLWE.castPoly_galoisAutomorph`, `Cslib.Crypto.RLWE.abs_galoisAutomorph_le`:
  signed-permutation coefficient action, constant-term preservation, modular reduction
  commutation, and `ℓ_∞` isometry when `Nat.Coprime k d`.
* `Cslib.Crypto.RLWE.zmod_twoMulPow_units_gen`: unique `5^e * (-1)^s` decomposition modulo `2 * d`
  for `d = 2 ^ m`, `1 ≤ m`.
* `Cslib.Crypto.RLWE.halfTrace_cancel`, `Cslib.Crypto.RLWE.halfTrace_cancel_of_support`:
  single-step half-trace coefficient doubling and annihilation.
* `Cslib.Crypto.RLWE.sum_galoisAutomorph_eq_const`,
  `Cslib.Crypto.RLWE.sum_galoisAutomorph_five_neg_eq_const`: full Galois trace over arbitrary
  commutative rings `R` and its `⟨5⟩ × ⟨-1⟩` factorization.

## References

Background references for cyclotomic/negacyclic RLWE automorphisms and trace packing (primary PDFs
were not locally inspected for internal theorem/section locators):

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012.
* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib

/-! ### Coefficient Ring Maps and Negacyclic Monomials -/

/-- Lift a coefficient ring homomorphism `f : R →+* S` coefficientwise to a ring homomorphism
`Negacyclic R d →+* Negacyclic S d`. -/
@[expose] def mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} (f : R →+* S) :
    Negacyclic R d →+* Negacyclic S d where
  toFun p := Negacyclic.ofCoeffs (f ∘ p.coeffs)
  map_one' := by
    ext i
    simp only [Function.comp_apply, Negacyclic.coeffs_one]
    split_ifs <;> simp
  map_mul' p q := by
    ext i
    simpa only [Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_mul] using
      congrFun (map_negacyclicMul f p.coeffs q.coeffs) i
  map_zero' := by
    ext i
    simp
  map_add' p q := by
    ext i
    simp

@[simp] theorem coeffs_mapPoly {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (p : Negacyclic R d) (i : Fin d) :
    (mapPoly f p).coeffs i = f (p.coeffs i) := rfl

/-- Coefficientwise reduction of an integer negacyclic polynomial modulo `q`. -/
@[expose] def castPoly {d q : ℕ} : Negacyclic ℤ d →+* Negacyclic (ZMod q) d :=
  mapPoly (Int.castRingHom (ZMod q))

@[simp] theorem coeffs_castPoly {d q : ℕ} (p : Negacyclic ℤ d) (i : Fin d) :
    (castPoly (q := q) p).coeffs i = (p.coeffs i : ZMod q) := rfl

theorem mapPoly_smul {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (r : R) (p : Negacyclic R d) :
    mapPoly f (r • p) = f r • mapPoly f p := by
  ext i
  simp

/-- The monomial `X^e mod (X^d + 1)` in `Negacyclic R d`: coefficient `(-1)^(e / d)` at degree
`e % d` and `0` elsewhere. -/
@[expose] def negacyclicMonomial {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    Negacyclic R d :=
  Negacyclic.ofCoeffs fun i => if e % d = i.val then (-1 : R) ^ (e / d) else 0

@[simp] theorem coeffs_negacyclicMonomial {R : Type*} [CommRing R] {d : ℕ}
    (e : ℕ) (i : Fin d) :
    (negacyclicMonomial (R := R) (d := d) e).coeffs i =
      if e % d = i.val then (-1 : R) ^ (e / d) else 0 := rfl

/-- The indeterminate `X mod (X^d + 1)` in `Negacyclic R d`. -/
@[expose] def negacyclicX {R : Type*} [CommRing R] {d : ℕ} : Negacyclic R d :=
  negacyclicMonomial 1

@[simp] theorem negacyclicMonomial_zero {R : Type*} [CommRing R] {d : ℕ} :
    negacyclicMonomial (R := R) (d := d) 0 = 1 := by
  ext i
  simp only [coeffs_negacyclicMonomial, Nat.zero_mod, Nat.zero_div, pow_zero,
    Negacyclic.coeffs_one]
  by_cases hi : i.val = 0 <;> simp [hi, eq_comm]

private theorem add_mod_eq_ite {d : ℕ} (hpos : 0 < d) (e₁ e₂ : ℕ) :
    (e₁ + e₂) % d = if e₁ % d + e₂ % d < d then e₁ % d + e₂ % d else e₁ % d + e₂ % d - d := by
  have hm1 := Nat.mod_lt e₁ hpos
  have hm2 := Nat.mod_lt e₂ hpos
  rw [Nat.add_mod]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem add_div_eq_ite {d : ℕ} (hpos : 0 < d) (e₁ e₂ : ℕ) :
    (e₁ + e₂) / d = if e₁ % d + e₂ % d < d then e₁ / d + e₂ / d else e₁ / d + e₂ / d + 1 := by
  have hm1 := Nat.mod_lt e₁ hpos
  have hm2 := Nat.mod_lt e₂ hpos
  have h1d := Nat.div_add_mod e₁ d
  have h2d := Nat.div_add_mod e₂ d
  split_ifs with hlt
  · have hsum : e₁ + e₂ = d * (e₁ / d + e₂ / d) + (e₁ % d + e₂ % d) := by linarith
    rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]
  · have hmul : d * (e₁ / d + e₂ / d + 1) = d * (e₁ / d) + d * (e₂ / d) + d := by ring
    have hsum : e₁ + e₂ = d * (e₁ / d + e₂ / d + 1) + (e₁ % d + e₂ % d - d) := by omega
    have hlt' : e₁ % d + e₂ % d - d < d := by omega
    rw [hsum, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt', add_zero]

theorem negacyclicMonomial_add {R : Type*} [CommRing R] {d : ℕ} (e₁ e₂ : ℕ) :
    negacyclicMonomial (R := R) (d := d) (e₁ + e₂) =
      negacyclicMonomial e₁ * negacyclicMonomial e₂ := by
  ext i
  have hpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  let j₀ : Fin d := ⟨e₂ % d, Nat.mod_lt e₂ hpos⟩
  rw [Finset.sum_eq_single j₀]
  · have hmod := add_mod_eq_ite hpos e₁ e₂
    have hdiv := add_div_eq_ite hpos e₁ e₂
    have hm1 := Nat.mod_lt e₁ hpos
    have hm2 := Nat.mod_lt e₂ hpos
    simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, rotMatrix, Matrix.of_apply]
    by_cases hji : e₂ % d ≤ i.val
    · rw [dite_eq_left hji]
      by_cases h1 : e₁ % d = i.val - e₂ % d
      · have hlt : e₁ % d + e₂ % d < d := by omega
        rw [ite_eq_left (show (e₁ + e₂) % d = i.val by rw [hmod, ite_eq_left hlt]; omega),
          ite_eq_left h1, hdiv, ite_eq_left hlt, pow_add]
      · have hne : (e₁ + e₂) % d ≠ i.val := by
          rw [hmod]
          split_ifs <;> omega
        rw [ite_eq_right hne, ite_eq_right h1, zero_mul]
    · rw [dite_eq_right hji]
      by_cases h1 : e₁ % d = d + i.val - e₂ % d
      · have hge : ¬ e₁ % d + e₂ % d < d := by omega
        rw [ite_eq_left (show (e₁ + e₂) % d = i.val by rw [hmod, ite_eq_right hge]; omega),
          ite_eq_left h1, hdiv, ite_eq_right hge, pow_succ, pow_add]
        ring
      · have hne : (e₁ + e₂) % d ≠ i.val := by
          rw [hmod]
          split_ifs <;> omega
        rw [ite_eq_right hne, ite_eq_right h1, neg_zero, zero_mul]
  · intro j _ hj
    have hne : e₂ % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

theorem negacyclicMonomial_eq_pow {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    negacyclicMonomial (R := R) (d := d) e = negacyclicX ^ e := by
  induction e with
  | zero => simp [negacyclicMonomial_zero]
  | succ e ih =>
    rw [pow_succ, ← ih, negacyclicX, ← negacyclicMonomial_add]

theorem negacyclicX_pow_d {R : Type*} [CommRing R] {d : ℕ} :
    negacyclicX (R := R) (d := d) ^ d = -1 := by
  rw [← negacyclicMonomial_eq_pow]
  ext i
  have hpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [coeffs_negacyclicMonomial, Nat.mod_self, Nat.div_self hpos,
    pow_one, Negacyclic.coeffs_neg, Pi.neg_apply, Negacyclic.coeffs_one]
  by_cases hi : i.val = 0 <;> simp [hi, eq_comm]

theorem negacyclicX_pow_two_mul_d {R : Type*} [CommRing R] {d : ℕ} :
    negacyclicX (R := R) (d := d) ^ (2 * d) = 1 := by
  rw [mul_comm, pow_mul, negacyclicX_pow_d]
  ring

theorem negacyclicMonomial_add_d {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    negacyclicMonomial (R := R) (d := d) (e + d) = -negacyclicMonomial e := by
  rw [negacyclicMonomial_add, negacyclicMonomial_eq_pow d, negacyclicX_pow_d, mul_neg_one]

theorem negacyclicMonomial_mod_two_mul {R : Type*} [CommRing R] {d : ℕ} (e : ℕ) :
    negacyclicMonomial (R := R) (d := d) (e % (2 * d)) = negacyclicMonomial e := by
  conv_rhs => rw [← Nat.div_add_mod e (2 * d)]
  rw [negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add, pow_mul,
    negacyclicX_pow_two_mul_d, one_pow, one_mul]

theorem mapPoly_negacyclicMonomial {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (e : ℕ) :
    mapPoly f (negacyclicMonomial (d := d) e) = negacyclicMonomial e := by
  ext i
  simp only [coeffs_mapPoly, coeffs_negacyclicMonomial]
  split_ifs <;> simp

theorem eq_sum_coeffs_smul_negacyclicMonomial {R : Type*} [CommRing R] {d : ℕ}
    (p : Negacyclic R d) :
    p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial j.val := by
  ext i
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    coeffs_negacyclicMonomial, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt]
  · intro j _ hji
    have hne : j.val % d ≠ i.val := by
      rw [Nat.mod_eq_of_lt j.isLt]
      exact fun h => hji (Fin.ext h)
    simp [hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Multiplication by any negacyclic monomial `X^e` is an `ℓ_∞` isometry over `ℤ`. -/
theorem abs_negacyclicMonomial_mul_le {d : ℕ} (e : ℕ)
    {p : Negacyclic ℤ d} {B : ℤ} (hp : ∀ j, |p.coeffs j| ≤ B) (i : Fin d) :
    |(negacyclicMonomial e * p).coeffs i| ≤ B := by
  have hpos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [mul_comm, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, rotMatrix, Matrix.of_apply]
    split_ifs
    · exact hp _
    · simpa only [abs_neg] using hp _
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-! ### Galois Automorphisms on `Negacyclic R d` -/

private def galoisAutomorphAddMonoidHom {R : Type*} [CommRing R] {d : ℕ} (k : ℕ) :
    Negacyclic R d →ₗ[R] Negacyclic R d where
  toFun p := Negacyclic.ofCoeffs fun i =>
    ∑ j : Fin d, p.coeffs j * (negacyclicMonomial (R := R) (d := d) (j.val * k)).coeffs i
  map_add' p q := by
    ext i
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    ext i
    simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

private theorem galoisAutomorphAddMonoidHom_apply {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (p : Negacyclic R d) :
    galoisAutomorphAddMonoidHom k p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial (j.val * k) := by
  ext i
  simp [galoisAutomorphAddMonoidHom]

private theorem galoisAutomorphAddMonoidHom_monomial {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (e : ℕ) :
    galoisAutomorphAddMonoidHom k (negacyclicMonomial (R := R) (d := d) e) =
      negacyclicMonomial (e * k) := by
  by_cases hd : d = 0
  · subst hd
    ext i
    exact i.elim0
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [galoisAutomorphAddMonoidHom_apply, Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte]
    have he : e * k = d * (k * (e / d)) + e % d * k := by
      calc e * k = (d * (e / d) + e % d) * k := by rw [Nat.div_add_mod]
        _ = d * (k * (e / d)) + e % d * k := by ring
    have hneg : ((-1 : R) ^ (e / d)) • (1 : Negacyclic R d) =
        (-1 : Negacyclic R d) ^ (e / d) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
    rw [he, negacyclicMonomial_eq_pow, negacyclicMonomial_eq_pow, pow_add,
      pow_mul (negacyclicX (R := R) (d := d)) d, negacyclicX_pow_d,
      pow_mul (-1 : Negacyclic R d) k, hk.neg_one_pow, ← hneg, smul_mul_assoc, one_mul]
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- For any odd `k : ℕ`, the Galois ring endomorphism `τ_k : Negacyclic R d →+* Negacyclic R d`
induced by `X ↦ X^k` on `R[X] / (X^d + 1)`. When `Nat.Coprime k d` (in particular whenever
`d = 2^m`), `τ_k` is a ring automorphism and an `ℓ_∞` isometry on `ℤ`. -/
@[expose] def galoisAutomorph {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) : Negacyclic R d →+* Negacyclic R d where
  toFun p := Negacyclic.ofCoeffs fun i =>
    ∑ j : Fin d, p.coeffs j * (negacyclicMonomial (R := R) (d := d) (j.val * k)).coeffs i
  map_one' := by
    change galoisAutomorphAddMonoidHom k (1 : Negacyclic R d) = 1
    rw [← negacyclicMonomial_zero, galoisAutomorphAddMonoidHom_monomial k hk, zero_mul,
      negacyclicMonomial_zero]
  map_mul' p q := by
    let F := galoisAutomorphAddMonoidHom (R := R) (d := d) k
    change F (p * q) = F p * F q
    calc F (p * q)
        = F (∑ j : Fin d, q.coeffs j • ∑ i : Fin d,
            p.coeffs i • negacyclicMonomial (i.val + j.val)) := by
          congr 1
          conv_lhs =>
            rw [eq_sum_coeffs_smul_negacyclicMonomial p,
              eq_sum_coeffs_smul_negacyclicMonomial q]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
            ← negacyclicMonomial_add]
      _ = ∑ j : Fin d, q.coeffs j • ∑ i : Fin d,
            p.coeffs i • (negacyclicMonomial (i.val * k) * negacyclicMonomial (j.val * k)) := by
          simp only [map_sum, map_smul, F, galoisAutomorphAddMonoidHom_monomial k hk]
          simp only [add_mul, negacyclicMonomial_add]
      _ = F p * F q := by
          rw [galoisAutomorphAddMonoidHom_apply k p, galoisAutomorphAddMonoidHom_apply k q]
          simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  map_zero' := by
    ext i
    simp
  map_add' p q := by
    ext i
    simp only [Negacyclic.coeffs_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem galoisAutomorph_apply {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    galoisAutomorph k hk p = ∑ j : Fin d, p.coeffs j • negacyclicMonomial (j.val * k) :=
  galoisAutomorphAddMonoidHom_apply k p

@[simp] theorem galoisAutomorph_monomial {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (e : ℕ) :
    galoisAutomorph k hk (negacyclicMonomial (R := R) (d := d) e) =
      negacyclicMonomial (e * k) :=
  galoisAutomorphAddMonoidHom_monomial k hk e

@[simp] theorem galoisAutomorph_X {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) :
    galoisAutomorph k hk (negacyclicX (R := R) (d := d)) = negacyclicX ^ k := by
  conv_lhs => rw [negacyclicX]
  rw [galoisAutomorph_monomial, one_mul, negacyclicMonomial_eq_pow]

theorem galoisAutomorph_smul {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (r : R) (p : Negacyclic R d) :
    galoisAutomorph k hk (r • p) = r • galoisAutomorph k hk p :=
  (galoisAutomorphAddMonoidHom (R := R) (d := d) k).map_smul r p

@[simp] theorem galoisAutomorph_algebraMap {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (r : R) :
    galoisAutomorph k hk (algebraMap R (Negacyclic R d) r) =
      algebraMap R (Negacyclic R d) r := by
  rw [Algebra.algebraMap_eq_smul_one, galoisAutomorph_smul, map_one]

/-- Composition of Galois automorphisms: `τ_{k₁} (τ_{k₂} p) = τ_{k₁ * k₂} p`. -/
theorem galoisAutomorph_comp {R : Type*} [CommRing R] {d : ℕ}
    {k₁ k₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂) (p : Negacyclic R d) :
    galoisAutomorph k₁ hk₁ (galoisAutomorph k₂ hk₂ p) =
      galoisAutomorph (k₁ * k₂) (hk₁.mul hk₂) p := by
  rw [galoisAutomorph_apply k₂ hk₂, map_sum, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [galoisAutomorph_smul, galoisAutomorph_monomial, mul_assoc, mul_comm k₂ k₁]

/-- `galoisAutomorph` depends on `k` only modulo `2 * d`. -/
theorem galoisAutomorph_congr {R : Type*} [CommRing R] {d : ℕ}
    {k₁ k₂ : ℕ} (hk₁ : Odd k₁) (hk₂ : Odd k₂) (hmod : k₁ % (2 * d) = k₂ % (2 * d))
    (p : Negacyclic R d) :
    galoisAutomorph k₁ hk₁ p = galoisAutomorph k₂ hk₂ p := by
  rw [galoisAutomorph_apply, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← negacyclicMonomial_mod_two_mul (j.val * k₁),
    ← negacyclicMonomial_mod_two_mul (j.val * k₂), Nat.mul_mod, Nat.mul_mod j.val k₂, hmod]

@[simp] theorem galoisAutomorph_one {R : Type*} [CommRing R] {d : ℕ}
    (p : Negacyclic R d) :
    galoisAutomorph 1 odd_one p = p := by
  conv_rhs => rw [eq_sum_coeffs_smul_negacyclicMonomial p]
  simp [galoisAutomorph_apply]

/-- Coefficient ring maps commute with `galoisAutomorph`. -/
theorem mapPoly_galoisAutomorph {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (f : R →+* S) (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    mapPoly f (galoisAutomorph k hk p) = galoisAutomorph k hk (mapPoly f p) := by
  rw [galoisAutomorph_apply, map_sum, galoisAutomorph_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapPoly_smul, mapPoly_negacyclicMonomial, coeffs_mapPoly]

theorem castPoly_galoisAutomorph {d q : ℕ} (k : ℕ) (hk : Odd k) (p : Negacyclic ℤ d) :
    castPoly (q := q) (galoisAutomorph k hk p) = galoisAutomorph k hk (castPoly (q := q) p) :=
  mapPoly_galoisAutomorph (Int.castRingHom (ZMod q)) k hk p

/-- Under `Cslib.Crypto.negacyclicEquiv`, `negacyclicMonomial e` is `root(X^d + 1)^e`. -/
theorem negacyclicEquiv_negacyclicMonomial {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : d ≠ 0) (e : ℕ) :
    Cslib.Crypto.negacyclicEquiv hd (negacyclicMonomial (R := R) e) =
      AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ e := by
  have hroot : AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ d = -1 := by
    have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial R) ^ d + 1)
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one, add_eq_zero_iff_eq_neg] using h
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  rw [Cslib.Crypto.negacyclicEquiv_apply]
  let j₀ : Fin d := ⟨e % d, Nat.mod_lt e hpos⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [coeffs_negacyclicMonomial, j₀, ↓reduceIte, map_pow, map_neg, map_one]
    conv_rhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul, hroot]
  · intro j _ hj
    have hne : e % d ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [coeffs_negacyclicMonomial, hne]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- Bridge to Mathlib's `AdjoinRoot.lift`: across `Cslib.Crypto.negacyclicEquiv`,
`galoisAutomorph k hk` is the canonical quotient endomorphism `X ↦ X^k`. -/
theorem negacyclicEquiv_galoisAutomorph {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ}
    (hd : d ≠ 0) (k : ℕ) (hk : Odd k) (p : Negacyclic R d) :
    Cslib.Crypto.negacyclicEquiv hd (galoisAutomorph k hk p) =
      AdjoinRoot.lift (algebraMap R (AdjoinRoot ((Polynomial.X : Polynomial R) ^ d + 1)))
        (AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ k)
        (by
          have hroot : AdjoinRoot.root ((Polynomial.X : Polynomial R) ^ d + 1) ^ d = -1 := by
            have h := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial R) ^ d + 1)
            simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
              Polynomial.eval₂_one, add_eq_zero_iff_eq_neg] using h
          simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_one]
          rw [← pow_mul, mul_comm, pow_mul, hroot, hk.neg_one_pow, neg_add_cancel])
        (Cslib.Crypto.negacyclicEquiv hd p) := by
  rw [galoisAutomorph_apply, map_sum, Cslib.Crypto.negacyclicEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, negacyclicEquiv_negacyclicMonomial, Algebra.smul_def, map_mul, map_pow,
    AdjoinRoot.lift_root, ← pow_mul, mul_comm k j.val]
  congr 1
  exact (AdjoinRoot.lift_of _).symm

/-- General coefficient formula for `galoisAutomorph` as a sum over preimages mod `d`. -/
theorem coeffs_galoisAutomorph_eq_sum {R : Type*} [CommRing R] {d : ℕ}
    (k : ℕ) (hk : Odd k) (p : Negacyclic R d) (i : Fin d) :
    (galoisAutomorph k hk p).coeffs i =
      ∑ j : Fin d,
        if (j.val * k) % d = i.val then (-1 : R) ^ (j.val * k / d) * p.coeffs j else 0 := by
  rw [galoisAutomorph_apply, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Negacyclic.coeffs_smul, Pi.smul_apply, coeffs_negacyclicMonomial, smul_eq_mul]
  split_ifs <;> ring

private theorem mod_mul_injective {d k : ℕ} (hd : d ≠ 0) (hcop : Nat.Coprime k d) :
    Function.Injective (fun j : Fin d =>
      (⟨(j.val * k) % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd)⟩ : Fin d)) := by
  intro j₁ j₂ h
  have hmod : j₁.val * k ≡ j₂.val * k [MOD d] := Fin.mk.inj h
  have hj : j₁.val ≡ j₂.val [MOD d] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hj)

/-- Signed-permutation coefficient formula: when `Nat.Coprime k d`, `τ_k` moves coefficient `j`
to index `(j * k) % d` with sign `(-1)^(j * k / d)`. -/
theorem coeffs_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ}
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) (j : Fin d) :
    (galoisAutomorph k hk p).coeffs
        ⟨(j.val * k) % d, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ =
      (-1 : R) ^ (j.val * k / d) * p.coeffs j := by
  have hd : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) j.isLt).ne'
  rw [coeffs_galoisAutomorph_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : (j'.val * k) % d ≠ (j.val * k) % d := fun heq =>
      hj' (mod_mul_injective hd hcop (Fin.ext heq))
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Every output coefficient of `τ_k p` (for `Nat.Coprime k d`) equals a signed input coefficient
`(-1)^(j * k / d) * p.coeffs j` for a unique `j : Fin d`. -/
theorem exists_coeffs_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ}
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) (i : Fin d) :
    ∃ j : Fin d, (j.val * k) % d = i.val ∧
      (galoisAutomorph k hk p).coeffs i = (-1 : R) ^ (j.val * k / d) * p.coeffs j := by
  have hd : d ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) i.isLt).ne'
  have hbij := (Finite.injective_iff_bijective.mp (mod_mul_injective hd hcop)).2
  obtain ⟨j, hj⟩ := hbij i
  refine ⟨j, congrArg Fin.val hj, ?_⟩
  rw [← hj]
  exact coeffs_galoisAutomorph hk hcop p j

/-- `galoisAutomorph` fixes the constant coefficient whenever `Nat.Coprime k d`. -/
theorem coeffs_zero_galoisAutomorph {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    {k : ℕ} (hk : Odd k) (hcop : Nat.Coprime k d) (p : Negacyclic R d) :
    (galoisAutomorph k hk p).coeffs ⟨0, hd⟩ = p.coeffs ⟨0, hd⟩ := by
  simpa using coeffs_galoisAutomorph hk hcop p ⟨0, hd⟩

/-- `ℓ_∞` isometry of Galois automorphisms: over `ℤ`, when `Nat.Coprime k d`, every coefficient
of `τ_k p` has absolute value bounded by the `ℓ_∞` bound of `p`. -/
theorem abs_galoisAutomorph_le {d : ℕ} {k : ℕ} (hk : Odd k)
    (hcop : Nat.Coprime k d) {p : Negacyclic ℤ d} {B : ℤ}
    (hp : ∀ j, |p.coeffs j| ≤ B) (i : Fin d) :
    |(galoisAutomorph k hk p).coeffs i| ≤ B := by
  obtain ⟨j, _, hj⟩ := exists_coeffs_galoisAutomorph hk hcop p i
  rw [hj, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hp j

/-! ### `(ZMod (2 * 2^m))ˣ` Decomposition, Half-Trace, and Full Trace -/

private theorem two_mul_two_pow_eq (m : ℕ) : 2 * 2 ^ m = 2 ^ (m + 1) := by
  rw [pow_succ']

private theorem two_pow_div_two_eq {m : ℕ} (hm : 1 ≤ m) : 2 ^ m / 2 = 2 ^ (m - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', Nat.mul_div_right _ (by decide), Nat.add_sub_cancel]

private theorem unitFive_pow_mul_neg_one_inj {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun p : Fin (2 ^ m / 2) × Fin 2 =>
      (ZMod.unitFive (n := m + 1)) ^ p.1.val * (-1 : (ZMod (2 ^ (m + 1)))ˣ) ^ p.2.val) := by
  intro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ h
  dsimp only at h
  have hord5 : orderOf (ZMod.unitFive (n := m + 1)) = 2 ^ m / 2 := by
    rw [ZMod.orderOf_unitFive, two_pow_div_two_eq hm, show m + 1 - 2 = m - 1 by omega]
  have h2pow : 4 ≤ 2 ^ (m + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have : Nontrivial (ZMod (2 ^ (m + 1))) := ZMod.nontrivial_iff.mpr (by omega)
  have hordNeg : orderOf (-1 : (ZMod (2 ^ (m + 1)))ˣ) = 2 := by
    rw [Units.orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by omega)]
  have heq : (ZMod.unitFive (n := m + 1)) ^ ((e₁.val : ℤ) - (e₂.val : ℤ)) =
      (-1 : (ZMod (2 ^ (m + 1)))ˣ) ^ ((s₂.val : ℤ) - (s₁.val : ℤ)) := by
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    calc ZMod.unitFive ^ e₁.val * (ZMod.unitFive ^ e₂.val)⁻¹
        = (ZMod.unitFive ^ e₁.val * (-1) ^ s₁.val) *
            ((-1) ^ s₁.val)⁻¹ * (ZMod.unitFive ^ e₂.val)⁻¹ := by rw [mul_inv_cancel_right]
      _ = (ZMod.unitFive ^ e₂.val * (-1) ^ s₂.val) *
            ((-1) ^ s₁.val)⁻¹ * (ZMod.unitFive ^ e₂.val)⁻¹ := by rw [h]
      _ = (-1) ^ s₂.val * ((-1) ^ s₁.val)⁻¹ := by
          rw [mul_right_comm (ZMod.unitFive ^ e₂.val * (-1) ^ s₂.val),
            mul_comm (ZMod.unitFive ^ e₂.val), mul_inv_cancel_right]
  have hone5 : ZMod.unitFive ^ ((e₁.val : ℤ) - (e₂.val : ℤ)) = 1 :=
    Subgroup.disjoint_def.mp (ZMod.disjoint_zpowers_unitFive_neg_one (m + 1))
      ⟨_, rfl⟩ ⟨_, heq.symm⟩
  have hdvd5 : ((2 ^ m / 2 : ℕ) : ℤ) ∣ (e₁.val : ℤ) - (e₂.val : ℤ) := by
    simpa only [hord5] using orderOf_dvd_iff_zpow_eq_one.mpr hone5
  have hdvdNeg : (2 : ℤ) ∣ (s₂.val : ℤ) - (s₁.val : ℤ) := by
    simpa only [hordNeg, Nat.cast_ofNat] using
      orderOf_dvd_iff_zpow_eq_one.mpr (heq.symm.trans hone5)
  have he : e₁ = e₂ := by
    obtain ⟨c, hc⟩ := hdvd5
    have hlt1 : (e₁.val : ℤ) < (2 ^ m / 2 : ℕ) := Int.ofNat_lt.mpr e₁.isLt
    have hlt2 : (e₂.val : ℤ) < (2 ^ m / 2 : ℕ) := Int.ofNat_lt.mpr e₂.isLt
    have hzero : c = 0 := by nlinarith
    rw [hzero, mul_zero] at hc
    exact Fin.ext (by omega)
  have hs : s₁ = s₂ := by
    obtain ⟨c, hc⟩ := hdvdNeg
    have hlt1 : (s₁.val : ℤ) < 2 := Int.ofNat_lt.mpr s₁.isLt
    have hlt2 : (s₂.val : ℤ) < 2 := Int.ofNat_lt.mpr s₂.isLt
    have hzero : c = 0 := by omega
    rw [hzero, mul_zero] at hc
    exact Fin.ext (by omega)
  exact Prod.ext he hs

private theorem unitFive_pow_mul_neg_one_bij {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (fun p : Fin (2 ^ m / 2) × Fin 2 =>
      (ZMod.unitFive (n := m + 1)) ^ p.1.val * (-1 : (ZMod (2 ^ (m + 1)))ˣ) ^ p.2.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨unitFive_pow_mul_neg_one_inj hm, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two, two_pow_div_two_eq hm]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [pow_succ]

/-- Explicit bijection `Fin (2^m / 2) × Fin 2 ≃ (ZMod (2 * 2^m))ˣ` sending `(e, s)` to
`5^e * (-1)^s` for `1 ≤ m`. -/
noncomputable def zmodTwoMulPowUnitsEquiv {m : ℕ} (hm : 1 ≤ m) :
    Fin (2 ^ m / 2) × Fin 2 ≃ (ZMod (2 * 2 ^ m))ˣ :=
  (Equiv.ofBijective _ (unitFive_pow_mul_neg_one_bij hm)).trans
    (Units.mapEquiv (ZMod.ringEquivCongr (two_mul_two_pow_eq m).symm).toMulEquiv).toEquiv

theorem coe_zmodTwoMulPowUnitsEquiv {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (2 ^ m / 2) × Fin 2) :
    ((zmodTwoMulPowUnitsEquiv hm p : (ZMod (2 * 2 ^ m))ˣ) : ZMod (2 * 2 ^ m)) =
      (5 : ZMod (2 * 2 ^ m)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ m)) ^ p.2.val := by
  simp [zmodTwoMulPowUnitsEquiv, map_ofNat]

/-- Generators of `(ZMod (2 * d))ˣ` for `d = 2^m` (`1 ≤ m`): every odd `k` decomposes uniquely
modulo `2 * d` as `5^e * (-1)^s` with `e : Fin (d / 2)` and `s : Fin 2`. -/
theorem zmod_twoMulPow_units_gen {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : Odd k) :
    ∃! p : Fin (2 ^ m / 2) × Fin 2,
      (k : ZMod (2 * 2 ^ m)) =
        (5 : ZMod (2 * 2 ^ m)) ^ p.1.val * (-1 : ZMod (2 * 2 ^ m)) ^ p.2.val := by
  have hcop : Nat.Coprime k (2 * 2 ^ m) := by
    rw [two_mul_two_pow_eq]
    exact (Nat.coprime_two_right.mpr hk).pow_right (m + 1)
  let u : (ZMod (2 * 2 ^ m))ˣ := ZMod.unitOfCoprime k hcop
  refine ⟨(zmodTwoMulPowUnitsEquiv hm).symm u, ?_, ?_⟩
  · have h := coe_zmodTwoMulPowUnitsEquiv hm ((zmodTwoMulPowUnitsEquiv hm).symm u)
    rw [Equiv.apply_symm_apply] at h
    simpa only [u, ZMod.coe_unitOfCoprime] using h
  · intro p hp
    have hu : zmodTwoMulPowUnitsEquiv hm p = u := by
      apply Units.ext
      rw [coe_zmodTwoMulPowUnitsEquiv]
      simpa only [u, ZMod.coe_unitOfCoprime] using hp.symm
    exact (zmodTwoMulPowUnitsEquiv hm).eq_symm_apply.mpr hu

/-- `2^m / 2^r + 1` is odd whenever `r < m`. -/
theorem odd_two_pow_div_add_one {m r : ℕ} (hr : r < m) : Odd (2 ^ m / 2 ^ r + 1) := by
  have hdiv : 2 ^ m / 2 ^ r = 2 ^ (m - r) := Nat.pow_div hr.le (by decide)
  rw [hdiv]
  obtain ⟨t, ht⟩ : ∃ t, m - r = t + 1 := ⟨m - r - 1, by omega⟩
  rw [ht, pow_succ']
  exact ⟨2 ^ t, rfl⟩

/-- Half-trace cancellation: for `d = 2^m` and `r < m`, adding `τ_{d / 2^r + 1}(p)` to `p`
doubles every coefficient at index `i` with `2^(r+1) ∣ i` and annihilates every coefficient with
`2^r ∣ i` and `2^(r+1) ∤ i`. -/
theorem halfTrace_cancel {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m)) (i : Fin (2 ^ m)) (hi : 2 ^ r ∣ i.val) :
    (p + galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  obtain ⟨t, ht⟩ := hi
  have hdvd : 2 ^ r ∣ 2 ^ m := Nat.pow_dvd_pow 2 hr.le
  have hprod : i.val * (2 ^ m / 2 ^ r + 1) = t * 2 ^ m + i.val := by
    calc i.val * (2 ^ m / 2 ^ r + 1)
        = (2 ^ r * t) * (2 ^ m / 2 ^ r) + i.val := by rw [mul_add, mul_one, ht]
      _ = t * (2 ^ r * (2 ^ m / 2 ^ r)) + i.val := by ring
      _ = t * 2 ^ m + i.val := by rw [Nat.mul_div_cancel' hdvd]
  have hmod : (i.val * (2 ^ m / 2 ^ r + 1)) % 2 ^ m = i.val := by
    rw [hprod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hdiv : (i.val * (2 ^ m / 2 ^ r + 1)) / 2 ^ m = t := by
    rw [hprod, mul_comm t (2 ^ m), Nat.mul_add_div (Nat.two_pow_pos m),
      Nat.div_eq_of_lt i.isLt, add_zero]
  have hodd := odd_two_pow_div_add_one hr
  have htau := coeffs_galoisAutomorph hodd ((Nat.coprime_two_right.mpr hodd).pow_right m) p i
  have hidx : (⟨(i.val * (2 ^ m / 2 ^ r + 1)) % 2 ^ m,
      Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) = i := Fin.ext hmod
  rw [hidx, hdiv] at htau
  rw [Negacyclic.coeffs_add, Pi.add_apply, htau]
  have heven_iff : 2 ^ (r + 1) ∣ i.val ↔ Even t := by
    rw [ht, pow_succ, mul_dvd_mul_iff_left (Nat.two_pow_pos r).ne', even_iff_two_dvd]
  split_ifs with h2
  · rw [(heven_iff.mp h2).neg_one_pow, one_mul, two_mul]
  · have htodd : Odd t := Nat.not_even_iff_odd.mp fun hev => h2 (heven_iff.mpr hev)
    rw [htodd.neg_one_pow]
    ring

/-- If all coefficients of `p` at indices not divisible by `2^r` already vanish, then
`p + τ_{2^m / 2^r + 1}(p)` doubles indices divisible by `2^(r+1)` and zeroes all others. -/
theorem halfTrace_cancel_of_support {R : Type*} [CommRing R] {m r : ℕ} (hr : r < m)
    (p : Negacyclic R (2 ^ m))
    (hsupp : ∀ j : Fin (2 ^ m), ¬ 2 ^ r ∣ j.val → p.coeffs j = 0)
    (i : Fin (2 ^ m)) :
    (p + galoisAutomorph (2 ^ m / 2 ^ r + 1) (odd_two_pow_div_add_one hr) p).coeffs i =
      if 2 ^ (r + 1) ∣ i.val then 2 * p.coeffs i else 0 := by
  by_cases hi : 2 ^ r ∣ i.val
  · exact halfTrace_cancel hr p i hi
  · have hnot : ¬ 2 ^ (r + 1) ∣ i.val := fun h =>
      hi (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ r)) h)
    rw [ite_eq_right hnot, Negacyclic.coeffs_add, Pi.add_apply, hsupp i hi, zero_add]
    have hodd := odd_two_pow_div_add_one hr
    obtain ⟨j, hjmod, hjcoeff⟩ := exists_coeffs_galoisAutomorph hodd
      ((Nat.coprime_two_right.mpr hodd).pow_right m) p i
    have hjnot : ¬ 2 ^ r ∣ j.val := by
      intro hjdvd
      apply hi
      have h1 : 2 ^ r ∣ j.val * (2 ^ m / 2 ^ r + 1) := dvd_mul_of_dvd_left hjdvd _
      have h2 := (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 hr.le)).mpr h1
      rwa [hjmod] at h2
    rw [hjcoeff, hsupp j hjnot, mul_zero]

private theorem exists_two_pow_dvd_not_succ {m n : ℕ} (hn0 : n ≠ 0) (hnm : n < 2 ^ m) :
    ∃ r < m, 2 ^ r ∣ n ∧ ¬ 2 ^ (r + 1) ∣ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      have hk0 : k ≠ 0 := by omega
      have hkm : k < 2 ^ m := by rw [pow_succ'] at hnm; omega
      obtain ⟨r, hrm, hdvd, hndvd⟩ := ih hk0 hkm
      refine ⟨r + 1, by omega, ?_, ?_⟩
      · rw [pow_succ']
        exact mul_dvd_mul_left 2 hdvd
      · intro h
        rw [pow_succ'] at h
        exact hndvd ((mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h)
    · refine ⟨0, Nat.succ_pos m, by simp, by simpa using h2⟩

private theorem fin_add_double_mod {d : ℕ} (j δ : Fin d) :
    2 * (j + δ).val + 1 ≡ 2 * j.val + 1 + 2 * δ.val [MOD 2 * d] := by
  by_cases hlt : j.val + δ.val < d
  · have hv : (j + δ).val = j.val + δ.val := by
      simp only [Fin.val_add_eq_ite, ite_eq_right (not_le.mpr hlt)]
    rw [hv, show 2 * (j.val + δ.val) + 1 = 2 * j.val + 1 + 2 * δ.val by ring]
  · have hv : (j + δ).val = j.val + δ.val - d := by
      simp only [Fin.val_add_eq_ite, ite_eq_left (not_lt.mp hlt)]
    rw [hv]
    have hsub : 2 * (j.val + δ.val - d) + 1 + 2 * d = 2 * j.val + 1 + 2 * δ.val := by omega
    change (2 * (j.val + δ.val - d) + 1) % (2 * d) = _
    rw [← hsub, Nat.add_mod_right]

private theorem sum_negacyclicMonomial_odd_int {m : ℕ} {i : Fin (2 ^ m)} (hi : i.val ≠ 0) :
    (∑ j : Fin (2 ^ m),
      negacyclicMonomial (R := ℤ) (d := 2 ^ m) (i.val * (2 * j.val + 1))) = 0 := by
  obtain ⟨r, hrm, ⟨t, ht⟩, hndvd⟩ := exists_two_pow_dvd_not_succ hi i.isLt
  have htodd : Odd t := Nat.not_even_iff_odd.mp fun hev => hndvd <| by
    obtain ⟨u, rfl⟩ := even_iff_two_dvd.mp hev
    rw [ht, pow_succ]
    exact ⟨u, by ring⟩
  let d := 2 ^ m
  have : NeZero d := ⟨(Nat.two_pow_pos m).ne'⟩
  let δ : Fin d := ⟨2 ^ (m - r - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩
  have hid : i.val * (2 * δ.val) = t * d := by
    have h2δ : 2 * δ.val = 2 ^ (m - r) := by
      change 2 * 2 ^ (m - r - 1) = 2 ^ (m - r)
      rw [← pow_succ', show m - r - 1 + 1 = m - r by omega]
    rw [ht, h2δ, mul_assoc, mul_comm t, ← mul_assoc, ← pow_add,
      show r + (m - r) = m by omega, mul_comm]
  have hmod_t : (t * d) % (2 * d) = d := by
    obtain ⟨u, hu⟩ := htodd
    rw [hu, add_mul, one_mul, mul_assoc, mul_comm u d, ← mul_assoc, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos m; omega)
  let S : Negacyclic ℤ d := ∑ j : Fin d, negacyclicMonomial (i.val * (2 * j.val + 1))
  have hS : S = -S := by
    calc S = ∑ j : Fin d, negacyclicMonomial (i.val * (2 * (j + δ).val + 1)) :=
          (Equiv.sum_comp (Equiv.addRight δ) _).symm
      _ = ∑ j : Fin d, -negacyclicMonomial (i.val * (2 * j.val + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← negacyclicMonomial_add_d, ← negacyclicMonomial_mod_two_mul,
            ← negacyclicMonomial_mod_two_mul (i.val * (2 * j.val + 1) + d)]
          congr 1
          have hmul : i.val * (2 * (j + δ).val + 1) ≡
              i.val * (2 * j.val + 1) + t * d [MOD 2 * d] := by
            simpa only [mul_add, hid] using (fin_add_double_mod j δ).mul_left i.val
          change (i.val * (2 * (j + δ).val + 1)) % (2 * d) =
            (i.val * (2 * j.val + 1) + d) % (2 * d)
          rw [hmul, Nat.add_mod, hmod_t, Nat.add_mod (i.val * (2 * j.val + 1)) d,
            Nat.mod_eq_of_lt (show d < 2 * d by have := Nat.two_pow_pos m; omega)]
      _ = -S := by rw [Finset.sum_neg_distrib]
  ext k
  have hk := congrArg (fun p : Negacyclic ℤ d => p.coeffs k) hS
  simp only [Negacyclic.coeffs_neg, Pi.neg_apply] at hk
  change S.coeffs k = 0
  omega

/-- Full Galois trace identity: for `d = 2^m` over any commutative ring `R`, summing `τ_k(p)`
over all odd `k < 2 * d` annihilates all non-constant terms and scales the constant coefficient by
`d`. -/
theorem sum_galoisAutomorph_eq_const {R : Type*} [CommRing R] (m : ℕ)
    (p : Negacyclic R (2 ^ m)) :
    (∑ j : Fin (2 ^ m), galoisAutomorph (2 * j.val + 1) ⟨j.val, rfl⟩ p) =
      (2 ^ m : R) •
        algebraMap R (Negacyclic R (2 ^ m)) (p.coeffs ⟨0, Nat.two_pow_pos m⟩) := by
  have hmon : ∀ i : Fin (2 ^ m), i.val ≠ 0 →
      (∑ j : Fin (2 ^ m), negacyclicMonomial (R := R) (d := 2 ^ m) (i.val * (2 * j.val + 1))) =
        0 := by
    intro i hi
    have hint := congrArg (mapPoly (Int.castRingHom R)) (sum_negacyclicMonomial_odd_int hi)
    simpa only [map_sum, map_zero, mapPoly_negacyclicMonomial] using hint
  calc (∑ j : Fin (2 ^ m), galoisAutomorph (2 * j.val + 1) ⟨j.val, rfl⟩ p)
      = ∑ j : Fin (2 ^ m), ∑ i : Fin (2 ^ m),
          p.coeffs i • negacyclicMonomial (i.val * (2 * j.val + 1)) := by
        refine Finset.sum_congr rfl fun j _ => galoisAutomorph_apply _ _ p
    _ = ∑ i : Fin (2 ^ m), ∑ j : Fin (2 ^ m),
          p.coeffs i • negacyclicMonomial (i.val * (2 * j.val + 1)) := Finset.sum_comm
    _ = ∑ i : Fin (2 ^ m),
          p.coeffs i • ∑ j : Fin (2 ^ m), negacyclicMonomial (i.val * (2 * j.val + 1)) := by
        simp only [Finset.smul_sum]
    _ = p.coeffs ⟨0, Nat.two_pow_pos m⟩ •
          ∑ j : Fin (2 ^ m), negacyclicMonomial (0 * (2 * j.val + 1)) := by
        rw [Finset.sum_eq_single ⟨0, Nat.two_pow_pos m⟩]
        · intro i _ hi
          rw [hmon i (fun h => hi (Fin.ext h)), smul_zero]
        · intro h0
          exact absurd (Finset.mem_univ _) h0
    _ = (2 ^ m : R) • algebraMap R (Negacyclic R (2 ^ m)) (p.coeffs ⟨0, Nat.two_pow_pos m⟩) := by
        simp only [zero_mul, negacyclicMonomial_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, Algebra.algebraMap_eq_smul_one]
        rw [← Nat.cast_smul_eq_nsmul R, smul_comm, Nat.cast_pow, Nat.cast_ofNat]

/-- Every product `5^e * (2 * 2^m - 1)^s` is odd. -/
theorem odd_five_pow_mul_neg_pow (m e s : ℕ) : Odd (5 ^ e * (2 * 2 ^ m - 1) ^ s) := by
  have h5 : Odd (5 ^ e) := Odd.pow ⟨2, rfl⟩
  have hneg : Odd (2 * 2 ^ m - 1) := by
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    exact ⟨2 ^ m - 1, by omega⟩
  exact h5.mul (Odd.pow hneg)

/-- Factored Galois trace identity for `d = 2^m` (`1 ≤ m`): summing `τ_{5^e * (2d - 1)^s}` over
`(e, s) ∈ Fin (d / 2) × Fin 2` equals the full Galois trace `(d : R) • p_0`. -/
theorem sum_galoisAutomorph_five_neg_eq_const {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (p : Negacyclic R (2 ^ m)) :
    (∑ s : Fin 2, ∑ e : Fin (2 ^ m / 2),
        galoisAutomorph (5 ^ e.val * (2 * 2 ^ m - 1) ^ s.val)
          (odd_five_pow_mul_neg_pow m e.val s.val) p) =
      (2 ^ m : R) •
        algebraMap R (Negacyclic R (2 ^ m)) (p.coeffs ⟨0, Nat.two_pow_pos m⟩) := by
  have h2d : 0 < 2 * 2 ^ m := by positivity
  have : NeZero (2 * 2 ^ m) := ⟨h2d.ne'⟩
  let toUnit : Fin (2 ^ m) → (ZMod (2 * 2 ^ m))ˣ := fun j =>
    ZMod.unitOfCoprime (2 * j.val + 1) (by
      rw [two_mul_two_pow_eq]
      exact (Nat.coprime_two_right.mpr ⟨j.val, rfl⟩).pow_right (m + 1))
  have htoUnit_bij : Function.Bijective toUnit := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro j₁ j₂ h
      have hval := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m)).val) h
      simp only [toUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
        Nat.mod_eq_of_lt (show 2 * j₁.val + 1 < 2 * 2 ^ m by omega),
        Nat.mod_eq_of_lt (show 2 * j₂.val + 1 < 2 * 2 ^ m by omega)] at hval
      exact Fin.ext (by omega)
    · rw [Fintype.card_fin, ZMod.card_units_eq_totient, two_mul_two_pow_eq,
        Nat.totient_prime_pow_succ Nat.prime_two]
      simp
  let eOdd : Fin (2 ^ m / 2) × Fin 2 ≃ Fin (2 ^ m) :=
    (zmodTwoMulPowUnitsEquiv hm).trans (Equiv.ofBijective toUnit htoUnit_bij).symm
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← sum_galoisAutomorph_eq_const m p,
    ← eOdd.sum_comp]
  refine Finset.sum_congr rfl fun ⟨e, s⟩ _ => ?_
  apply galoisAutomorph_congr
  have hunit : toUnit (eOdd (e, s)) = zmodTwoMulPowUnitsEquiv hm (e, s) :=
    Equiv.apply_symm_apply (Equiv.ofBijective toUnit htoUnit_bij) _
  have hcoe := congrArg (fun u : (ZMod (2 * 2 ^ m))ˣ => (u : ZMod (2 * 2 ^ m))) hunit
  rw [coe_zmodTwoMulPowUnitsEquiv] at hcoe
  have hmod_eq : ((5 ^ e.val * (2 * 2 ^ m - 1) ^ s.val : ℕ) : ZMod (2 * 2 ^ m)) =
      ((2 * (eOdd (e, s)).val + 1 : ℕ) : ZMod (2 * 2 ^ m)) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self_sub_one]
    simpa only [toUnit, ZMod.coe_unitOfCoprime] using hcoe.symm
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hmod_eq

end Cslib.Crypto.RLWE
