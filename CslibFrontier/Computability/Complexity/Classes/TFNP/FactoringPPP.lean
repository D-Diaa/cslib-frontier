/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses.Completeness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Crypto.Computational.Factoring
import CslibFrontier.Crypto.Computational.RSAAttacks
import CslibFrontier.Tactic.EncLen
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Multiplicative Order Witnesses and Special-Form Integer Factoring in `PPP`

This module places modular exponentiation order-finding (or factoring) and its dyadic order-halving
refinement in Papadimitriou's pigeonhole search class `PPP` ([Papadimitriou1994PPAD]), and derives
deterministic `PPP` factoring witnesses for odd integers `N` where `-1` is a quadratic nonresidue
modulo `N` (including all Blum semiprimes) following Buresh-Oppenheim ([BureshOppenheim2006]) and
Jeřábek ([Jerabek2016], Section 1, p. 380):

* **Order multiples or factoring in `PPP`** (`OrderMultipleOrFactor`,
  `OrderMultipleOrFactor_mem_FNP`,
  `OrderMultipleOrFactor_mem_PPP`): on input `(N, g)` with `1 < N` and `0 < g < N`, mapping
  `e ∈ {0, 1}^{|N|}` to `g ^ e mod N` yields either `g ^ e ≡ 1 [MOD N]` (`e > 0`, hitting the zero
  codeword `g ^ 0 = 1`) or a collision `g ^ u ≡ g ^ v [MOD N]` (`0 ≤ u < v`), from which
  `gcd(g ^ u, N)` extracts a proper factor or `g ^ (v - u) ≡ 1 [MOD N]`.
* **Dyadic order halving in `PPP`** (`FactorOrOrderWitness`, `FactorOrOrderWitness_mem_FNP`,
  `FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor`, `FactorOrOrderWitness_mem_PPP`):
  writing `e = 2 ^ s * t` with `t` odd and repeatedly squaring `g ^ t mod N` reduces
  `FactorOrOrderWitness` in polynomial time to `OrderMultipleOrFactor`, returning either a proper
  factor of `N` (from a nontrivial square root of `1 mod N`), an odd `t > 0` with
  `g ^ t ≡ 1 [MOD N]`, or an exponent `r > 0` with `g ^ r ≡ -1 [MOD N]`.
* **Factoring when `-1` is a non-square modulo `N`**
  (`FactorOrOrderWitness_factor_of_not_isSquare_neg_one`,
  `FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three`,
  `FactorOrOrderWitness_factor_of_blum_jacobi`; [BureshOppenheim2006]; [Jerabek2016], Section 1,
  p. 380): for any odd `N > 1` with `¬ IsSquare (-1 : ZMod N)` (in particular whenever some prime
  `q ≡ 3 [MOD 4]` divides `N`) and any base `0 < g < N` with `¬ IsSquare (g : ZMod N)` and
  `jacobiSym (g : ℤ) N ≠ jacobiSym (-1) N`, every solution of `FactorOrOrderWitness (N, g)` is a
  proper factor of `N`; in particular, for any Blum modulus `N = p * q` (`p, q` prime,
  `p ≡ q ≡ 3 [MOD 4]`) and `0 < g < p * q` with `jacobiSym (g : ℤ) (p * q) = -1`, every solution
  encodes `(true, p)` or `(true, q)`.

*Scope relative to [BureshOppenheim2006] and [Jerabek2016]*: this module proves `PPP` membership of
the order-witness search problem and deterministic factor extraction given a base `g` meeting the
quadratic-character hypothesis (covering both `N ≡ 1 [MOD 4]` via `jacobiSym g N = -1` and
`N ≡ 3 [MOD 4]` via `jacobiSym g N = 1` with `g` a quadratic nonresidue); it does not formalize the
randomized base-sampling reduction or Jeřábek's `PWPP` reduction for arbitrary composite integers
([Jerabek2016], Section 3, Theorem 3.7).

## Main definitions

* `Cslib.Complexity.encOrderWitness`: bit-string encoding `encProd encBool encNat` of tagged
  `(Bool × ℕ)` witnesses.
* `Cslib.Complexity.OrderMultipleOrFactor`: total search problem returning either a proper divisor
  of `N` or `0 < x < 2 ^ N.bits.length` with `powMod N g x = 1`.
* `Cslib.Complexity.FactorOrOrderWitness`: total search problem returning either `(true, d)` for a
  proper divisor `d` of `N` or `(false, r)` with `0 < r < 2 ^ N.bits.length` and either `r` odd and
  `powMod N g r = 1`, or `(powMod N g r + 1) % N = 0`.

## Main statements

* `Cslib.Complexity.OrderMultipleOrFactor_mem_PPP`:
  `OrderMultipleOrFactor ∈ PPP (encProd encNat encNat)`.
* `Cslib.Complexity.FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor`,
  `Cslib.Complexity.FactorOrOrderWitness_mem_PPP`: Levin reduction from `FactorOrOrderWitness` to
  `OrderMultipleOrFactor` and `FactorOrOrderWitness ∈ PPP (encProd encNat encNat)`.
* `Cslib.Complexity.FactorOrOrderWitness_factor_of_not_isSquare_neg_one`,
  `Cslib.Complexity.FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three`,
  `Cslib.Complexity.FactorOrOrderWitness_factor_of_blum_jacobi`: deterministic `PPP` factor
  extraction for odd integers with `-1` a quadratic nonresidue modulo `N` and Blum semiprimes
  ([BureshOppenheim2006]; [Jerabek2016], Section 1, p. 380).

## References

* [J. Buresh-Oppenheim, *On the TFNP Complexity of Factoring*][BureshOppenheim2006]
* [E. Jeřábek, *Integer Factoring and Modular Square Roots*][Jerabek2016]
* [C. H. Papadimitriou, *On the Complexity of the Parity Argument and Other Inefficient Proofs of
  Existence*][Papadimitriou1994PPAD]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNatPair : (ℕ × ℕ) ↪ List Bool := encProd encNat encNat

private theorem length_encNat_le_of_lt {a b : ℕ} (h : a < b) :
    (encNat a).length ≤ (encNat b).length := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size h.le

private theorem computableInPolyTime_enc {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun a => enc a) enc encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_bitsLen {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a => (f a).bits.length) encIn encUnary :=
  ComputableInPolyTime.length_bits.comp
    ((ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hf)

private theorem computableInPolyTime_binaryWord {α : Type} {encIn : α ↪ List Bool}
    {w : α → ℕ} {val : α → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hval : ComputableInPolyTime val encIn encNat) :
    ComputableInPolyTime (fun a => binaryWord (w a) (val a)) encIn encBits := by
  have hbits : ComputableInPolyTime (fun a => (val a).bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits)
      fun _ => rfl).comp hval
  have hpad : ComputableInPolyTime (fun a => w a - (val a).bits.length) encIn encUnary :=
    ComputableInPolyTime.unary_sub.comp (hw.prod (ComputableInPolyTime.length_bits.comp hbits))
  simpa only [binaryWord, Function.comp_def] using
    ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.bitsReplicate false).comp hpad)
      (ComputableInPolyTime.bitsReverse.comp hbits)

private theorem computableInPolyTime_decide_validBase :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => decide (1 < q.1.1 ∧ 0 < q.1.2 ∧ q.1.2 < q.1.1))
      (encProd encNatPair encBits) encBool :=
  let hP := fst encNatPair encBits
  (bool_and' (binary_lt' (const 1) hP.fst')
    (bool_and' (binary_lt' (const 0) hP.snd') (binary_lt' hP.snd' hP.fst'))).of_enc_eq fun q => by
      by_cases h1 : 1 < q.1.1 <;> by_cases h2 : 0 < q.1.2 <;> by_cases h3 : q.1.2 < q.1.1 <;>
        simp [h1, h2, h3]

private theorem bits_length_le_iff_lt_two_pow {x N : ℕ} :
    x.bits.length ≤ N.bits.length ↔ x < 2 ^ N.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_le]

private theorem binaryValue_zeroVertex (k : ℕ) : binaryValue (zeroVertex k) = 0 := by
  simpa [zeroVertex, binaryValue] using binaryValue_replicate_false_append k []

section OrderFactorPPP

/-- Encoding of a tagged witness `(isFactor, value)` for `FactorOrOrderWitness`. -/
abbrev encOrderWitness : (Bool × ℕ) ↪ List Bool := encProd encBool encNat

/-- Bit-width `N.bits.length` of the pigeonhole map for modular exponentiation modulo `N`. -/
private def powModPigeonWidth (p : ℕ × ℕ) : ℕ := p.1.bits.length

/-- Pigeonhole map on `{0, 1} ^ (N.bits.length)` mapping `u` to `g ^ (binaryValue u) % N`. -/
private def powModPigeonMap : (ℕ × ℕ) × List Bool → List Bool
  | ((N, g), u) =>
    if 1 < N then binaryWord N.bits.length (powMod N g (binaryValue u)) else u

/-- Total search problem `OrderMultipleOrFactor`: given `(N, g)` with `1 < N` and `0 < g < N`,
find a binary natural `x` that is either a proper factor of `N` or a positive exponent
`0 < x < 2 ^ N.bits.length` with `g ^ x % N = 1`; for other pairs, accept `[]`. -/
def OrderMultipleOrFactor (p : ℕ × ℕ) (w : List Bool) : Prop :=
  if 1 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 then
    ∃ x : ℕ, w = encNat x ∧
      ((1 < x ∧ x < p.1 ∧ x ∣ p.1) ∨
        (0 < x ∧ x < 2 ^ p.1.bits.length ∧ powMod p.1 p.2 x = 1))
  else
    w = []

private theorem length_powModPigeonMap {p : ℕ × ℕ} {u : List Bool}
    (hu : u.length = powModPigeonWidth p) :
    (powModPigeonMap (p, u)).length = powModPigeonWidth p := by
  unfold powModPigeonWidth at hu ⊢
  unfold powModPigeonMap
  dsimp only
  split_ifs with hN
  · have hlt : powMod p.1 p.2 (binaryValue u) < 2 ^ p.1.bits.length := by
      rw [powMod_of_ne_zero (by omega)]
      exact lt_trans (Nat.mod_lt _ (by omega))
        (by rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self p.1)
    exact length_binaryWord hlt
  · exact hu

/-- Recovery map extracting a proper factor or a positive order multiple from a `pigeonRel`
collision of `powModPigeonMap`. -/
private def orderMultipleRecover : (ℕ × ℕ) × List Bool → List Bool
  | ((N, g), w) =>
    if 1 < N ∧ 0 < g ∧ g < N then
      if Nat.gcd g N ≠ 1 then
        encNat (Nat.gcd g N)
      else
        let k := N.bits.length
        let x := binaryValue (w.take k)
        let y := binaryValue (w.drop k)
        encNat (if x < y then y - x else x - y)
    else
      []

/-- Soundness of the pigeonhole collision reduction for `OrderMultipleOrFactor`. -/
private theorem orderMultipleOrFactor_of_pigeonRel {p : ℕ × ℕ} {w : List Bool}
    (hw : pigeonRel powModPigeonWidth powModPigeonMap p w) :
    OrderMultipleOrFactor p (orderMultipleRecover (p, w)) := by
  obtain ⟨N, g⟩ := p
  unfold OrderMultipleOrFactor orderMultipleRecover
  dsimp only
  by_cases hvalid : 1 < N ∧ 0 < g ∧ g < N
  · obtain ⟨hN1, hg0, hgN⟩ := hvalid
    simp only [hN1, hg0, hgN, and_self, ↓reduceIte]
    by_cases hgcd : Nat.gcd g N ≠ 1
    · rw [ite_eq_left hgcd]
      have hpos : 0 < Nat.gcd g N := Nat.gcd_pos_of_pos_left N hg0
      have hle : Nat.gcd g N ≤ g := Nat.gcd_le_left N hg0
      exact ⟨Nat.gcd g N, rfl, Or.inl ⟨by omega, lt_of_le_of_lt hle hgN, Nat.gcd_dvd_right g N⟩⟩
    · rw [ite_eq_right hgcd]
      have hcop : Nat.Coprime g N := not_not.mp hgcd
      obtain ⟨hwlen, hsol⟩ := hw
      set k := N.bits.length
      change w.length = 2 * k at hwlen
      set u := w.take k
      set v := w.drop k
      have hu_len : u.length = k := by simp only [u, List.length_take, hwlen]; omega
      have hv_len : v.length = k := by simp only [v, List.length_drop, hwlen]; omega
      set x := binaryValue u
      set y := binaryValue v
      have hx_lt : x < 2 ^ k := hu_len ▸ binaryValue_lt_two_pow u
      have hy_lt : y < 2 ^ k := hv_len ▸ binaryValue_lt_two_pow v
      rcases hsol with hzero | ⟨huv_ne, hcoll⟩
      · exfalso
        have hval := congrArg binaryValue hzero
        simp only [powModPigeonMap, powModPigeonWidth, hN1, ↓reduceIte, binaryValue_binaryWord,
          binaryValue_zeroVertex, powMod_of_ne_zero (by omega : N ≠ 0)] at hval
        have hdvd : N ∣ g ^ x := Nat.dvd_of_mod_eq_zero hval
        have hcop_pow : Nat.Coprime (g ^ x) N := hcop.pow_left x
        have hdvd1 : N ∣ 1 := by
          have := Nat.dvd_gcd hdvd (dvd_refl N)
          rwa [hcop_pow.gcd_eq_one] at this
        have := Nat.le_of_dvd (by decide) hdvd1
        omega
      · have hxy_ne : x ≠ y := fun heq =>
          huv_ne (binaryValue_injective_of_length_eq (hu_len.trans hv_len.symm) heq)
        have hval := congrArg binaryValue hcoll
        simp only [powModPigeonMap, hN1, ↓reduceIte, binaryValue_binaryWord,
          powMod_of_ne_zero (by omega : N ≠ 0)] at hval
        set e := if x < y then y - x else x - y
        have he_pos : 0 < e := by unfold e; split_ifs <;> omega
        have he_lt : e < 2 ^ k := by unfold e; split_ifs <;> omega
        have hmod : g ^ e ≡ 1 [MOD N] := by
          unfold e
          split_ifs with hlt
          · have hmul : g ^ x * g ^ (y - x) ≡ g ^ x * 1 [MOD N] := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
              exact hval.symm
            exact Nat.ModEq.cancel_left_of_coprime (hcop.pow_left x).symm.gcd_eq_one hmul
          · have hgt : y < x := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hxy_ne.symm
            have hmul : g ^ y * g ^ (x - y) ≡ g ^ y * 1 [MOD N] := by
              rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one]
              exact hval
            exact Nat.ModEq.cancel_left_of_coprime (hcop.pow_left y).symm.gcd_eq_one hmul
        have hpow_one : powMod N g e = 1 := by
          rw [powMod_of_ne_zero (by omega)]
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hN1] using hmod
        exact ⟨e, rfl, Or.inr ⟨he_pos, he_lt, hpow_one⟩⟩
  · simp [hvalid]

/-- `OrderMultipleOrFactor` belongs to `FNP encNatPair`. -/
theorem OrderMultipleOrFactor_mem_FNP : OrderMultipleOrFactor ∈ FNP (encProd encNat encNat) := by
  refine mem_FNP.mpr ⟨⟨Polynomial.X, fun p w h => ?_⟩,
    fun q =>
      let N := q.1.1
      let g := q.1.2
      if 1 < N ∧ 0 < g ∧ g < N then
        let x := Decoder.nat.decode q.2
        decide (encNat x = q.2) &&
          ((decide (1 < x) && decide (x < N) && decide (N % x = 0)) ||
            (decide (0 < x) && decide (x.bits.length ≤ N.bits.length) &&
              decide (powMod N g x = 1)))
      else
        decide (q.2 = []),
    ?_, fun p w => ?_⟩
  · unfold OrderMultipleOrFactor at h
    split_ifs at h with hv
    · rcases h with ⟨x, rfl, ⟨-, hlt, -⟩ | ⟨-, hlt, -⟩⟩
      · have h1 := length_encNat_le_of_lt hlt
        simp only [Polynomial.eval_X, length_encProd]
        omega
      · have h1 : (encNat x).length ≤ p.1.bits.length := by
          simp only [encNat_apply]
          rw [Nat.size_eq_bits_len]
          exact Nat.size_le.2 hlt
        simp only [Polynomial.eval_X, length_encProd, encNat_apply] at h1 ⊢
        omega
    · simp [h]
  · have hP := fst encNatPair encBits
    have hN := hP.fst'
    have hg := hP.snd'
    have hw := snd encNatPair encBits
    have hx := Decoder.nat.computableInPolyTime.comp hw
    have hcond := computableInPolyTime_decide_validBase
    have henc : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => encNat (Decoder.nat.decode q.2))
        (encProd encNatPair encBits) encBits := (computableInPolyTime_enc encNat).comp hx
    have hpow := computableInPolyTime_powMod hN hg hx
    have hbl_le : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool =>
          decide ((Decoder.nat.decode q.2).bits.length ≤ q.1.1.bits.length))
        (encProd encNatPair encBits) encBool :=
      unary_le.comp ((computableInPolyTime_bitsLen hx).prod (computableInPolyTime_bitsLen hN))
    have hbranch : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool =>
          decide (encNat (Decoder.nat.decode q.2) = q.2) &&
            ((decide (1 < Decoder.nat.decode q.2) && decide (Decoder.nat.decode q.2 < q.1.1) &&
                decide (q.1.1 % Decoder.nat.decode q.2 = 0)) ||
              (decide (0 < Decoder.nat.decode q.2) &&
                decide ((Decoder.nat.decode q.2).bits.length ≤ q.1.1.bits.length) &&
                decide (powMod q.1.1 q.1.2 (Decoder.nat.decode q.2) = 1))))
        (encProd encNatPair encBits) encBool :=
      bool_and' (decide_eq' henc hw)
        (bool_or'
          (bool_and' (bool_and' (binary_lt' (const 1) hx) (binary_lt' hx hN))
            (decide_eq' (binary_mod' hN hx) (const 0)))
          (bool_and' (bool_and' (binary_lt' (const 0) hx) hbl_le)
            (decide_eq' hpow (const 1))))
    exact hcond.ite_decide hbranch (decide_eq' hw (const []))
  · obtain ⟨N, g⟩ := p
    dsimp only
    by_cases hv : 1 < N ∧ 0 < g ∧ g < N
    · rw [OrderMultipleOrFactor, ite_eq_left hv, ite_eq_left hv]
      constructor
      · rintro ⟨x, rfl, ⟨h1, hlt, hdvd⟩ | ⟨h0, hlt, hpow⟩⟩
        · rw [Decoder.nat.decode_enc]
          simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
        · rw [Decoder.nat.decode_enc]
          simp [h0, bits_length_le_iff_lt_two_pow.2 hlt, hpow]
      · intro h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨heq, ⟨⟨h1, hlt⟩, hmod⟩ | ⟨⟨h0, hlen⟩, hpow⟩⟩ := h
        · exact ⟨Decoder.nat.decode w, heq.symm, Or.inl ⟨h1, hlt, Nat.dvd_of_mod_eq_zero hmod⟩⟩
        · exact ⟨Decoder.nat.decode w, heq.symm,
            Or.inr ⟨h0, bits_length_le_iff_lt_two_pow.1 hlen, hpow⟩⟩
    · rw [OrderMultipleOrFactor, ite_eq_right hv, ite_eq_right hv]
      simp

/-- **`OrderMultipleOrFactor ∈ PPP`**: finding either a proper factor of `N` or a positive
multiple of the multiplicative order of `g` modulo `N` is in `PPP`. -/
theorem OrderMultipleOrFactor_mem_PPP : OrderMultipleOrFactor ∈ PPP (encProd encNat encNat) := by
  have hw_pt : ComputableInPolyTime powModPigeonWidth encNatPair encUnary :=
    computableInPolyTime_bitsLen (fst encNat encNat)
  have hP := fst encNatPair encBits
  have hN := hP.fst'
  have hg := hP.snd'
  have hu := snd encNatPair encBits
  have hmap_pt : ComputableInPolyTime powModPigeonMap (encProd encNatPair encBits) encBits := by
    refine ((binary_lt' (const 1) hN).ite_decide
      (computableInPolyTime_binaryWord (computableInPolyTime_bitsLen hN)
        (computableInPolyTime_powMod hN hg (bitsBinaryValue.comp hu))) hu).of_enc_eq ?_
    rintro ⟨⟨N, g⟩, u⟩
    rfl
  have hrec_pt :
      ComputableInPolyTime orderMultipleRecover (encProd encNatPair encBits) encBits := by
    have hcond := computableInPolyTime_decide_validBase
    have hgcd := binary_gcd' hg hN
    have hne1 : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => decide (Nat.gcd q.1.2 q.1.1 ≠ 1))
        (encProd encNatPair encBits) encBool :=
      (bool_not.comp (decide_eq' hgcd (const 1))).of_enc_eq fun q => by
        by_cases h : Nat.gcd q.1.2 q.1.1 = 1 <;> simp [h]
    have hk := computableInPolyTime_bitsLen hN
    have htake : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => q.2.take q.1.1.bits.length)
        (encProd encNatPair encBits) encBits := by fun_prop
    have hdrop : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => q.2.drop q.1.1.bits.length)
        (encProd encNatPair encBits) encBits := by fun_prop
    have hx := bitsBinaryValue.comp htake
    have hy := bitsBinaryValue.comp hdrop
    have hdiff := (binary_lt' hx hy).ite_decide (binary_sub' hy hx) (binary_sub' hx hy)
    refine (hcond.ite_decide
      (hne1.ite_decide ((computableInPolyTime_enc encNat).comp hgcd)
        ((computableInPolyTime_enc encNat).comp hdiff))
      (const [])).of_enc_eq ?_
    rintro ⟨⟨N, g⟩, w⟩
    rfl
  have hlen : PreservesWidth powModPigeonWidth powModPigeonMap :=
    fun _ _ hu => length_powModPigeonMap hu
  exact mem_PPP.mpr ⟨OrderMultipleOrFactor_mem_FNP, powModPigeonWidth, powModPigeonMap, hw_pt,
    hmap_pt, hlen, .of_isTotalSearch (isTotalSearch_pigeonRel hlen) id' hrec_pt
      fun _ _ hw => orderMultipleOrFactor_of_pigeonRel hw⟩

/-! #### Dyadic order halving and `FactorOrOrderWitness ∈ PPP` -/

/-- One halving step stripping a factor of `2` when even. -/
private def stripTwoStep (e : ℕ) : ℕ :=
  if e % 2 = 0 then e / 2 else e

/-- The odd part of `e`, computed by `e.size` iterations of `stripTwoStep`. -/
private def oddPart (e : ℕ) : ℕ :=
  stripTwoStep^[e.size] e

private theorem stripTwoStep_le (e : ℕ) : stripTwoStep e ≤ e := by
  unfold stripTwoStep; split_ifs <;> omega

private theorem iterate_stripTwoStep_inv (e i : ℕ) :
    (stripTwoStep^[i] e) ∣ e ∧
      ((stripTwoStep^[i] e) % 2 = 1 ∨ 2 ^ i * (stripTwoStep^[i] e) = e) := by
  induction i with
  | zero => exact ⟨dvd_refl e, Or.inr (by simp)⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hdvd, hpart⟩ := ih
    set x := stripTwoStep^[i] e
    unfold stripTwoStep
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte]
      have h2x : 2 * (x / 2) = x := by omega
      refine ⟨dvd_trans ⟨2, by omega⟩ hdvd, Or.inr ?_⟩
      rcases hpart with hodd | heq
      · omega
      · rw [pow_succ, mul_assoc, h2x, heq]
    · simp only [hx, ↓reduceIte]
      exact ⟨hdvd, Or.inl (by omega)⟩

private theorem oddPart_dvd (e : ℕ) : oddPart e ∣ e :=
  (iterate_stripTwoStep_inv e e.size).1

private theorem oddPart_le (e : ℕ) : oddPart e ≤ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [oddPart]
  · exact Nat.le_of_dvd he (oddPart_dvd e)

private theorem oddPart_pos {e : ℕ} (he : 0 < e) : 0 < oddPart e := by
  by_contra h0
  have : oddPart e = 0 := by omega
  have hdvd := oddPart_dvd e
  rw [this, zero_dvd_iff] at hdvd
  omega

private theorem oddPart_odd {e : ℕ} (he : 0 < e) : oddPart e % 2 = 1 := by
  obtain ⟨-, hpart⟩ := iterate_stripTwoStep_inv e e.size
  refine hpart.resolve_right fun heq => ?_
  change 2 ^ e.size * oddPart e = e at heq
  have hpos := oddPart_pos he
  have hlt : e < 2 ^ e.size := Nat.lt_size_self e
  have : 2 ^ e.size ≤ 2 ^ e.size * oddPart e := Nat.le_mul_of_pos_right _ hpos
  omega

private theorem exists_two_pow_mul_oddPart (e : ℕ) : ∃ s : ℕ, 2 ^ s * oddPart e = e := by
  suffices ∀ i, ∃ s, 2 ^ s * (stripTwoStep^[i] e) = e from this e.size
  intro i
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨s, hs⟩ := ih
    set x := stripTwoStep^[i] e
    unfold stripTwoStep
    split_ifs with hx
    · refine ⟨s + 1, ?_⟩
      rw [pow_succ, mul_assoc, show 2 * (x / 2) = x by omega, hs]
    · exact ⟨s, hs⟩

private theorem computableInPolyTime_oddPart {α : Type} {encIn : α ↪ List Bool} {e : α → ℕ}
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun a => oddPart (e a)) encIn encNat := by
  have hstep : ComputableInPolyTime stripTwoStep encNat encNat := by
    unfold stripTwoStep
    exact (decide_eq' (binary_mod' id' (const 2)) (const 0)).ite_decide
      (binary_div' id' (const 2)) id'
  have hbase : ComputableInPolyTime oddPart encNat encNat := by
    unfold oddPart
    refine iterate binary_size id' hstep .self fun n i _ => ?_
    have hle : ∀ j, stripTwoStep^[j] n ≤ n := fun j => by
      induction j with
      | zero => exact le_refl n
      | succ j ih => rw [Function.iterate_succ_apply']; exact le_trans (stripTwoStep_le _) ih
    exact length_encNat_mono (hle i)
  exact hbase.comp he

/-- One bounded squaring step on `(y, d)` tracking `y = g ^ d % N`, freezing as soon as
`y ^ 2 % N = 1` or `2 * d > e`. -/
private def orderHalvingStep (N e : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let y2 := st.1 * st.1 % N
  if y2 = 1 ∨ e < 2 * st.2 then st else (y2, 2 * st.2)

/-- Dyadic order halving: starting at `(powMod N g (oddPart e), oddPart e)`, square repeatedly for
`e.size` rounds, stopping right before hitting `1` modulo `N`. -/
private def orderHalving (N g e : ℕ) : ℕ × ℕ :=
  (orderHalvingStep N e)^[e.size] (powMod N g (oddPart e), oddPart e)

private theorem orderHalvingStep_bounds {N e : ℕ} {st : ℕ × ℕ}
    (h : st.1 ≤ max N 1 ∧ st.2 ≤ e) :
    (orderHalvingStep N e st).1 ≤ max N 1 ∧ (orderHalvingStep N e st).2 ≤ e := by
  unfold orderHalvingStep
  dsimp only
  split_ifs with hc
  · exact h
  · push Not at hc
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.mod_zero] at hc ⊢
      have : st.1 ≤ 1 := by simpa using h.1
      have hsq : st.1 * st.1 ≤ 1 := by nlinarith
      exact ⟨le_trans hsq (by omega), hc.2⟩
    · exact ⟨le_trans (Nat.mod_lt _ hN).le (le_max_left N 1), hc.2⟩

private theorem orderHalving_spec {N g e : ℕ} (hN : 1 < N) (he : 0 < e) (hpow : powMod N g e = 1) :
    let res := orderHalving N g e
    res.1 = powMod N g res.2 ∧ 0 < res.2 ∧ res.2 ≤ e ∧
      res.1 * res.1 % N = 1 ∧ (res.1 = 1 → res.2 % 2 = 1) := by
  obtain ⟨s, hs⟩ := exists_two_pow_mul_oddPart e
  have hge1 : g ^ e % N = 1 := by rwa [powMod_of_ne_zero (by omega)] at hpow
  have hinv : ∀ i,
      let st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
      st.1 = powMod N g st.2 ∧ 0 < st.2 ∧ st.2 ≤ e ∧
        (st.1 = 1 → st.2 = oddPart e) ∧
        (st.1 * st.1 % N = 1 ∨ (st.2 = 2 ^ i * oddPart e ∧ st.1 ≠ 1)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨rfl, oddPart_pos he, oddPart_le e, fun _ => rfl, ?_⟩
      by_cases h1 : powMod N g (oddPart e) * powMod N g (oddPart e) % N = 1
      · exact Or.inl h1
      · refine Or.inr ⟨by simp, fun h => h1 ?_⟩
        dsimp only [Function.iterate_zero_apply] at h
        rw [h, one_mul, Nat.mod_eq_of_lt hN]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      set st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
      obtain ⟨hval, hpos, hle, hone, hdisj⟩ := ih
      unfold orderHalvingStep
      dsimp only
      by_cases hsq1 : st.1 * st.1 % N = 1
      · rw [ite_eq_left (Or.inl hsq1)]
        exact ⟨hval, hpos, hle, hone, Or.inl hsq1⟩
      · obtain ⟨hd_eq, hne1⟩ := hdisj.resolve_left hsq1
        have hi_lt_s : i < s := by
          by_contra hge
          have hsi : s ≤ i := Nat.le_of_not_lt hge
          have hdvd_e : e ∣ st.2 :=
            calc e = 2 ^ s * oddPart e := hs.symm
              _ ∣ 2 ^ i * oddPart e := Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hsi) (oddPart e)
              _ = st.2 := hd_eq.symm
          obtain ⟨q, hq⟩ := hdvd_e
          have hst1 : st.1 = 1 := by
            rw [hval, powMod_of_ne_zero (by omega), hq, pow_mul, Nat.pow_mod, hge1, one_pow,
              Nat.mod_eq_of_lt hN]
          exact hne1 hst1
        have h2le : 2 * st.2 ≤ e := by
          calc 2 * st.2 = 2 * (2 ^ i * oddPart e) := by rw [hd_eq]
            _ = 2 ^ (i + 1) * oddPart e := by rw [← mul_assoc, pow_succ']
            _ ≤ 2 ^ s * oddPart e :=
              Nat.mul_le_mul_right (oddPart e)
                (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt hi_lt_s))
            _ = e := hs
        have hnot_cond : ¬ (st.1 * st.1 % N = 1 ∨ e < 2 * st.2) := by omega
        rw [ite_eq_right hnot_cond]
        have hnew_val : st.1 * st.1 % N = powMod N g (2 * st.2) := by
          rw [hval, powMod_of_ne_zero (by omega), powMod_of_ne_zero (by omega),
            Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add, ← Nat.two_mul]
        refine ⟨hnew_val, by omega, h2le, fun h => (hsq1 h).elim, Or.inr ⟨?_, hsq1⟩⟩
        rw [hd_eq, ← mul_assoc, pow_succ']
  obtain ⟨hval, hpos, hle, hone, hdisj⟩ := hinv e.size
  have hsq1 : (orderHalving N g e).1 * (orderHalving N g e).1 % N = 1 := by
    refine hdisj.resolve_right fun ⟨heq, _⟩ => ?_
    have hlt : e < 2 ^ e.size := Nat.lt_size_self e
    have h1 : 2 ^ e.size ≤ 2 ^ e.size * oddPart e := Nat.le_mul_of_pos_right _ (oddPart_pos he)
    change (orderHalving N g e).2 ≤ e at hle
    change (orderHalving N g e).2 = 2 ^ e.size * oddPart e at heq
    omega
  exact ⟨hval, hpos, hle, hsq1, fun h1 => hone h1 ▸ oddPart_odd he⟩

private theorem computableInPolyTime_orderHalvingStep :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => orderHalvingStep q.1.1.1 q.1.2 q.2)
      (encProd (encProd encNatPair encNat) encNatPair) encNatPair := by
  unfold orderHalvingStep
  have hpar := fst (encProd encNatPair encNat) encNatPair
  have hst := snd (encProd encNatPair encNat) encNatPair
  have hN' := hpar.fst'.fst'
  have he' := hpar.snd'
  have hy' := hst.fst'
  have hd' := hst.snd'
  have hy2 := binary_mod' (binary_mul' hy' hy') hN'
  have h2d := binary_mul' (const 2) hd'
  have hcond : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        decide (q.2.1 * q.2.1 % q.1.1.1 = 1 ∨ q.1.2 < 2 * q.2.2))
      (encProd (encProd encNatPair encNat) encNatPair) encBool :=
    (bool_or' (decide_eq' hy2 (const 1)) (binary_lt' he' h2d)).of_enc_eq fun q => by
      by_cases h1 : q.2.1 * q.2.1 % q.1.1.1 = 1 <;> by_cases h2 : q.1.2 < 2 * q.2.2 <;>
        simp [h1, h2]
  exact hcond.ite_decide hst (hy2.prod h2d)

private theorem iterate_orderHalvingStep_bounds (N g e i : ℕ) :
    let st := (orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)
    st.1 ≤ max N 1 ∧ st.2 ≤ e := by
  induction i with
  | zero =>
    refine ⟨?_, oddPart_le e⟩
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp [powMod]
    · rw [powMod_of_ne_zero hpos.ne']
      exact le_trans (Nat.mod_lt _ hpos).le (le_max_left _ _)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact orderHalvingStep_bounds ih

private theorem computableInPolyTime_orderHalving {α : Type} {encIn : α ↪ List Bool}
    {N g e : α → ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun a => orderHalving (N a) (g a) (e a)) encIn encNatPair := by
  have htriple : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => orderHalving x.1.1 x.1.2 x.2)
      (encProd encNatPair encNat) encNatPair := by
    have hcount : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2.size)
        (encProd encNatPair encNat) encUnary :=
      binary_size.comp (snd encNatPair encNat)
    have hodd : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => oddPart x.2)
        (encProd encNatPair encNat) encNat :=
      computableInPolyTime_oddPart (snd encNatPair encNat)
    have hinit : ComputableInPolyTime
        (fun x : (ℕ × ℕ) × ℕ => (powMod x.1.1 x.1.2 (oddPart x.2), oddPart x.2))
        (encProd encNatPair encNat) encNatPair :=
      (computableInPolyTime_powMod (fst encNatPair encNat).fst'
        (fst encNatPair encNat).snd' hodd).prod hodd
    unfold orderHalving
    refine iterateWith (par := fun x : (ℕ × ℕ) × ℕ => x)
      (count := fun x => x.2.size)
      (init := fun x => (powMod x.1.1 x.1.2 (oddPart x.2), oddPart x.2))
      (step := fun x => orderHalvingStep x.1.1 x.2)
      id' hcount hinit computableInPolyTime_orderHalvingStep
      (bound := fun x => 4 * (encProd encNatPair encNat x).length + 4)
      (PolyBounded.of_forall_le 4 1 fun x => by simp only [pow_one]; omega) ?_
    rintro ⟨⟨N, g⟩, e⟩ i _
    obtain ⟨hy, hd⟩ := iterate_orderHalvingStep_bounds N g e i
    have h1 : (encNat ((orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)).1).length ≤
        (encNat N).length + 1 := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · have hy1 : ((orderHalvingStep 0 e)^[i] (powMod 0 g (oddPart e), oddPart e)).1 ≤ 1 := by
          simpa using hy
        have h10 : (encNat 1).length = 1 := rfl
        exact (length_encNat_mono hy1).trans (by omega)
      · have hyN : ((orderHalvingStep N e)^[i] (powMod N g (oddPart e), oddPart e)).1 ≤ N := by
          have : max N 1 = N := max_eq_left hpos
          rwa [this] at hy
        exact (length_encNat_mono hyN).trans (Nat.le_succ _)
    have h2 := length_encNat_mono hd
    simp only [encNatPair, length_encProd] at h1 h2 ⊢
    omega
  exact htriple.comp ((hN.prod hg).prod he)

/-- Total search problem `FactorOrOrderWitness`: given `(N, g)` with `1 < N` and `0 < g < N`,
find a tagged binary natural `(tag, val)` (encoded by `encOrderWitness`) such that:
* if `tag = true`, then `val` is a proper factor of `N` (`1 < val < N ∧ val ∣ N`);
* if `tag = false`, then `0 < val < 2 ^ N.bits.length` and either `val` is odd with
  `g ^ val % N = 1` or `g ^ val + 1 ≡ 0 [MOD N]`.
For all other pairs, accept `[]`. -/
def FactorOrOrderWitness (p : ℕ × ℕ) (w : List Bool) : Prop :=
  if 1 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 then
    ∃ (tag : Bool) (val : ℕ), w = encOrderWitness (tag, val) ∧
      if tag then
        1 < val ∧ val < p.1 ∧ val ∣ p.1
      else
        0 < val ∧ val < 2 ^ p.1.bits.length ∧
          ((val % 2 = 1 ∧ powMod p.1 p.2 val = 1) ∨ (powMod p.1 p.2 val + 1) % p.1 = 0)
  else
    w = []

/-- `FactorOrOrderWitness` belongs to `FNP encNatPair`. -/
theorem FactorOrOrderWitness_mem_FNP : FactorOrOrderWitness ∈ FNP (encProd encNat encNat) := by
  let D := Decoder.pair Decoder.bool Decoder.nat
  refine mem_FNP.mpr ⟨⟨Polynomial.X + Polynomial.C 4, fun p w h => ?_⟩,
    fun q =>
      let N := q.1.1
      let g := q.1.2
      if 1 < N ∧ 0 < g ∧ g < N then
        let tv := D.decode q.2
        decide (encOrderWitness tv = q.2) &&
          if tv.1 then
            decide (1 < tv.2) && decide (tv.2 < N) && decide (N % tv.2 = 0)
          else
            decide (0 < tv.2) && decide (tv.2.bits.length ≤ N.bits.length) &&
              ((decide (tv.2 % 2 = 1) && decide (powMod N g tv.2 = 1)) ||
                decide ((powMod N g tv.2 + 1) % N = 0))
      else
        decide (q.2 = []),
    ?_, fun p w => ?_⟩
  · unfold FactorOrOrderWitness at h
    split_ifs at h with hv
    · rcases h with ⟨tag, val, rfl, hval⟩
      have hbt : (encBool tag).length = 1 := by cases tag <;> rfl
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, encOrderWitness,
        length_encProd, hbt]
      cases tag
      · simp only [Bool.false_eq_true, ↓reduceIte] at hval
        have hlen : (encNat val).length ≤ p.1.bits.length := by
          simp only [encNat_apply]
          rw [Nat.size_eq_bits_len]
          exact Nat.size_le.2 hval.2.1
        simp only [encNat_apply] at hlen ⊢
        omega
      · simp only [↓reduceIte] at hval
        have hlen := length_encNat_le_of_lt hval.2.1
        omega
    · simp [h]
  · have hN := (fst encNatPair encBits).fst'
    have hg := (fst encNatPair encBits).snd'
    have hw := snd encNatPair encBits
    have hD : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => D.decode q.2)
        (encProd encNatPair encBits) encOrderWitness := D.computableInPolyTime.comp hw
    have hval := hD.snd'
    have hpow := computableInPolyTime_powMod hN hg hval
    have hbl_le : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List Bool => decide ((D.decode q.2).2.bits.length ≤ q.1.1.bits.length))
        (encProd encNatPair encBits) encBool :=
      unary_le.comp ((computableInPolyTime_bitsLen hval).prod (computableInPolyTime_bitsLen hN))
    have htrue_br := bool_and' (bool_and' (binary_lt' (const 1) hval) (binary_lt' hval hN))
      (decide_eq' (binary_mod' hN hval) (const 0))
    have hfalse_br := bool_and' (bool_and' (binary_lt' (const 0) hval) hbl_le)
      (bool_or'
        (bool_and' (decide_eq' (binary_mod' hval (const 2)) (const 1)) (decide_eq' hpow (const 1)))
        (decide_eq' (binary_mod' (binary_add' hpow (const 1)) hN) (const 0)))
    exact computableInPolyTime_decide_validBase.ite_decide
      (bool_and' (decide_eq' ((computableInPolyTime_enc encOrderWitness).comp hD) hw)
        (hD.fst'.ite htrue_br hfalse_br))
      (decide_eq' hw (const []))
  · obtain ⟨N, g⟩ := p
    dsimp only
    by_cases hv : 1 < N ∧ 0 < g ∧ g < N
    · rw [FactorOrOrderWitness, ite_eq_left hv, ite_eq_left hv]
      constructor
      · rintro ⟨tag, val, rfl, hval⟩
        rw [show encOrderWitness (tag, val) = encProd encBool encNat (tag, val) from rfl,
          D.decode_enc]
        cases tag
        · simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢
          obtain ⟨h0, hlt, hor⟩ := hval
          simp [h0, bits_length_le_iff_lt_two_pow.2 hlt, hor]
        · simp only [↓reduceIte] at hval ⊢
          obtain ⟨h1, hlt, hdvd⟩ := hval
          simp [h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd]
      · intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨heq, hbr⟩ := h
        refine ⟨(D.decode w).1, (D.decode w).2, heq.symm, ?_⟩
        cases htag : (D.decode w).1
        · simp only [htag, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hbr ⊢
          exact ⟨hbr.1.1, bits_length_le_iff_lt_two_pow.1 hbr.1.2, hbr.2⟩
        · simp only [htag, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbr ⊢
          exact ⟨hbr.1.1, hbr.1.2, Nat.dvd_of_mod_eq_zero hbr.2⟩
    · rw [FactorOrOrderWitness, ite_eq_right hv, ite_eq_right hv]
      simp

/-- Recovery map translating an `OrderMultipleOrFactor` solution into a `FactorOrOrderWitness`
solution via dyadic order halving and `gcd`. -/
private def factorOrOrderRecover : (ℕ × ℕ) × List Bool → List Bool
  | ((N, g), w) =>
    if 1 < N ∧ 0 < g ∧ g < N then
      let x := Decoder.nat.decode w
      if 1 < x ∧ x < N ∧ N % x = 0 then
        encOrderWitness (true, x)
      else
        let res := orderHalving N g x
        if res.1 = 1 ∨ (res.1 + 1) % N = 0 then
          encOrderWitness (false, res.2)
        else
          encOrderWitness (true, Nat.gcd (res.1 + 1) N)
    else
      []

/-- `FactorOrOrderWitness` search-reduces to `OrderMultipleOrFactor` via dyadic order halving. -/
theorem FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor :
    SearchReducible (encProd encNat encNat) (encProd encNat encNat)
      FactorOrOrderWitness OrderMultipleOrFactor := by
  have hP := fst encNatPair encBits
  have hN := hP.fst'
  have hg := hP.snd'
  have hw := snd encNatPair encBits
  have hcond := computableInPolyTime_decide_validBase
  have hx : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => Decoder.nat.decode q.2)
      (encProd encNatPair encBits) encNat := Decoder.nat.computableInPolyTime.comp hw
  have hfac_cond : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        decide (1 < Decoder.nat.decode q.2 ∧ Decoder.nat.decode q.2 < q.1.1 ∧
          q.1.1 % Decoder.nat.decode q.2 = 0))
      (encProd encNatPair encBits) encBool :=
    (bool_and' (binary_lt' (const 1) hx)
      (bool_and' (binary_lt' hx hN)
        (decide_eq' (binary_mod' hN hx) (const 0)))).of_enc_eq fun q => by
        by_cases h1 : 1 < Decoder.nat.decode q.2 <;>
          by_cases h2 : Decoder.nat.decode q.2 < q.1.1 <;>
          by_cases h3 : q.1.1 % Decoder.nat.decode q.2 = 0 <;>
          simp [h1, h2, h3]
  have hhalv := computableInPolyTime_orderHalving hN hg hx
  have hy := hhalv.fst'
  have hd := hhalv.snd'
  have htriv_root : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool =>
        decide ((orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 = 1 ∨
          ((orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 + 1) % q.1.1 = 0))
      (encProd encNatPair encBits) encBool :=
    (bool_or' (decide_eq' hy (const 1))
      (decide_eq' (binary_mod' (binary_add' hy (const 1)) hN) (const 0))).of_enc_eq fun q => by
        by_cases h1 : (orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 = 1 <;>
          by_cases h2 : ((orderHalving q.1.1 q.1.2 (Decoder.nat.decode q.2)).1 + 1) % q.1.1 = 0 <;>
          simp [h1, h2]
  have henc_w := computableInPolyTime_enc encOrderWitness
  have hrec_pt :
      ComputableInPolyTime factorOrOrderRecover (encProd encNatPair encBits) encBits := by
    refine (hcond.ite_decide
      (hfac_cond.ite_decide
        (henc_w.comp ((const true).prod hx))
        (htriv_root.ite_decide
          (henc_w.comp ((const false).prod hd))
          (henc_w.comp ((const true).prod (binary_gcd' (binary_add' hy (const 1)) hN)))))
      (const [])).of_enc_eq ?_
    rintro ⟨⟨N, g⟩, w⟩
    rfl
  refine .of_isTotalSearch (PPP_subset_TFNP OrderMultipleOrFactor_mem_PPP).2 id' hrec_pt ?_
  rintro ⟨N, g⟩ w hw
  unfold OrderMultipleOrFactor at hw
  unfold FactorOrOrderWitness factorOrOrderRecover
  dsimp only at hw ⊢
  by_cases hvalid : 1 < N ∧ 0 < g ∧ g < N
  · obtain ⟨hN1, hg0, hgN⟩ := hvalid
    simp only [hN1, hg0, hgN, and_self, ↓reduceIte] at hw ⊢
    obtain ⟨x, rfl, hsol⟩ := hw
    rw [Decoder.nat.decode_enc]
    by_cases hfac : 1 < x ∧ x < N ∧ N % x = 0
    · simp only [hfac]
      exact ⟨true, x, rfl, hfac.1, hfac.2.1, Nat.dvd_of_mod_eq_zero hfac.2.2⟩
    · simp only [hfac, ↓reduceIte]
      have hord : 0 < x ∧ x < 2 ^ N.bits.length ∧ powMod N g x = 1 :=
        hsol.resolve_left fun ⟨h1, hlt, hdvd⟩ => hfac ⟨h1, hlt, Nat.dvd_iff_mod_eq_zero.1 hdvd⟩
      obtain ⟨hx0, hx_lt, hpow⟩ := hord
      have hsp := orderHalving_spec hN1 hx0 hpow
      dsimp only at hsp
      obtain ⟨hy_val, hd0, hd_le, hysq, hy1_odd⟩ := hsp
      set res := orderHalving N g x
      by_cases htriv : res.1 = 1 ∨ (res.1 + 1) % N = 0
      · simp only [htriv, ↓reduceIte]
        refine ⟨false, res.2, rfl, hd0, lt_of_le_of_lt hd_le hx_lt, ?_⟩
        rcases htriv with hy1 | hyneg
        · exact Or.inl ⟨hy1_odd hy1, hy_val.symm.trans hy1⟩
        · exact Or.inr (hy_val ▸ hyneg)
      · simp only [htriv, ↓reduceIte]
        push Not at htriv
        have hy_lt : res.1 < N := by
          rw [hy_val, powMod_of_ne_zero (by omega)]
          exact Nat.mod_lt _ (by omega)
        have hsq_mod : res.1 ^ 2 ≡ 1 [MOD N] := by
          rw [sq, Nat.ModEq, hysq, Nat.mod_eq_of_lt hN1]
        have hone : ¬ res.1 ≡ 1 [MOD N] := by
          rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hN1]
          exact htriv.1
        have hneg : ¬ res.1 + 1 ≡ 0 [MOD N] := by
          rw [Nat.ModEq, Nat.zero_mod]
          exact htriv.2
        obtain ⟨h1, hlt⟩ := Cslib.Crypto.gcd_add_one_proper_of_sq_modEq_one hsq_mod hone hneg
        exact ⟨true, Nat.gcd (res.1 + 1) N, rfl, h1, hlt, Nat.gcd_dvd_right (res.1 + 1) N⟩
  · simp [hvalid]

/-- **`FactorOrOrderWitness ∈ PPP`**: finding either a proper factor of `N`, an odd positive
exponent `t` with `g ^ t ≡ 1 [MOD N]`, or a positive exponent `e` with `g ^ e ≡ -1 [MOD N]`
belongs to `PPP`. -/
theorem FactorOrOrderWitness_mem_PPP : FactorOrOrderWitness ∈ PPP (encProd encNat encNat) :=
  FactorOrOrderWitness_searchReducible_OrderMultipleOrFactor.mem_PPP
    FactorOrOrderWitness_mem_FNP OrderMultipleOrFactor_mem_PPP


/-- **Deterministic `PPP` factor extraction when `-1` is a quadratic nonresidue modulo `N`**
([BureshOppenheim2006]; [Jerabek2016], Section 1, p. 380): for any odd `N > 1` such that `-1` is
not a square in `ZMod N` and any `0 < g < N` such that `g` is not a square in `ZMod N` and
`jacobiSym (g : ℤ) N ≠ jacobiSym (-1) N` (covering both `N ≡ 1 [MOD 4]` with `jacobiSym g N = -1`
and `N ≡ 3 [MOD 4]` with `jacobiSym g N = 1`), every solution of `FactorOrOrderWitness (N, g)`
encodes `(true, d)` for a proper divisor `1 < d < N` of `N`. -/
theorem FactorOrOrderWitness_factor_of_not_isSquare_neg_one {N g : ℕ} {w : List Bool}
    (hN1 : 1 < N) (hg0 : 0 < g) (hgN : g < N)
    (hnsq_neg : ¬ IsSquare (-1 : ZMod N)) (hnsq_g : ¬ IsSquare (g : ZMod N))
    (hJ : jacobiSym (g : ℤ) N ≠ jacobiSym (-1) N)
    (hw : FactorOrOrderWitness (N, g) w) :
    ∃ d : ℕ, w = encOrderWitness (true, d) ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  have hvalid : 1 < N ∧ 0 < g ∧ g < N := ⟨hN1, hg0, hgN⟩
  simp only [FactorOrOrderWitness, hvalid, and_self, ↓reduceIte] at hw
  obtain ⟨tag, val, rfl, hval⟩ := hw
  cases tag with
  | true => exact ⟨val, rfl, hval⟩
  | false =>
    exfalso
    rcases hval with ⟨-, -, ⟨hodd, hpow1⟩ | hneg1⟩
    · rw [powMod_of_ne_zero (by omega)] at hpow1
      have hgZ : (g : ZMod N) ^ val = 1 := by
        have h1 : ((g ^ val % N : ℕ) : ZMod N) = (1 : ℕ) := congrArg Nat.cast hpow1
        simpa [ZMod.natCast_mod] using h1
      refine hnsq_g ⟨(g : ZMod N) ^ (val / 2 + 1), ?_⟩
      rw [← pow_add, show val / 2 + 1 + (val / 2 + 1) = val + 1 by omega, pow_succ, hgZ, one_mul]
    · rw [powMod_of_ne_zero (by omega)] at hneg1
      have hdvd : N ∣ g ^ val + 1 :=
        Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.add_mod] using hneg1)
      have hgZ : (g : ZMod N) ^ val = -1 := by
        have h0 : ((g ^ val + 1 : ℕ) : ZMod N) = 0 :=
          (ZMod.natCast_eq_zero_iff (g ^ val + 1) N).2 hdvd
        push_cast at h0
        exact eq_neg_of_add_eq_zero_left h0
      rcases Nat.even_or_odd val with ⟨k, rfl⟩ | hodd
      · exact hnsq_neg ⟨(g : ZMod N) ^ k, by rw [← pow_add, hgZ]⟩
      · have hmod : ((g : ℤ) ^ val) ≡ (-1 : ℤ) [ZMOD (N : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simpa using hgZ
        have hJeq : jacobiSym ((g : ℤ) ^ val) N = jacobiSym (-1) N := jacobiSym.mod_left' hmod
        rw [jacobiSym.pow_left] at hJeq
        have hJval : jacobiSym (g : ℤ) N = 0 ∨ jacobiSym (g : ℤ) N = 1 ∨
            jacobiSym (g : ℤ) N = -1 := jacobiSym.trichotomy (g : ℤ) N
        have hpow_self : (jacobiSym (g : ℤ) N) ^ val = jacobiSym (g : ℤ) N := by
          rcases hJval with h | h | h
          · rw [h, zero_pow hodd.pos.ne']
          · rw [h, one_pow]
          · rw [h, hodd.neg_one_pow]
        exact hJ (hpow_self ▸ hJeq)

/-- Specialization of `FactorOrOrderWitness_factor_of_not_isSquare_neg_one` to integers
`N ≡ 1 [MOD 4]` divisible by a prime `q ≡ 3 [MOD 4]` and bases `0 < g < N` with
`jacobiSym (g : ℤ) N = -1` ([BureshOppenheim2006]; [Jerabek2016], Section 1, p. 380). -/
theorem FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three {N q g : ℕ} {w : List Bool}
    (hN4 : N % 4 = 1) (hN1 : 1 < N) (hq : q.Prime) (hq3 : q % 4 = 3) (hqN : q ∣ N)
    (hg0 : 0 < g) (hgN : g < N) (hJ : jacobiSym (g : ℤ) N = -1)
    (hw : FactorOrOrderWitness (N, g) w) :
    ∃ d : ℕ, w = encOrderWitness (true, d) ∧ 1 < d ∧ d < N ∧ d ∣ N := by
  have hodd : Odd N := Nat.odd_iff.mpr (by omega)
  have hnsq_neg : ¬ IsSquare (-1 : ZMod N) := fun ⟨r, hr⟩ => by
    have : Fact q.Prime := ⟨hq⟩
    have hsq : IsSquare (-1 : ZMod q) :=
      ⟨ZMod.castHom hqN (ZMod q) r,
        by simpa [map_neg, map_one, map_mul] using (congrArg (ZMod.castHom hqN (ZMod q)) hr)⟩
    exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).1 hsq hq3
  have hnsq_g : ¬ IsSquare (g : ZMod N) := by
    rintro ⟨r, hr⟩
    let _ : NeZero N := ⟨by omega⟩
    have hmod : (g : ℤ) ≡ (r.val : ℤ) ^ 2 [ZMOD (N : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, sq]
      push_cast
      simpa [ZMod.natCast_zmod_val] using hr
    have hJr := (jacobiSym.mod_left' (b := N) hmod).symm.trans hJ
    have hge : 0 ≤ jacobiSym ((r.val : ℤ) ^ 2) N := by
      rw [jacobiSym.pow_left]
      exact sq_nonneg _
    omega
  have hJneg1 : jacobiSym (-1) N = 1 := by
    rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_mod_four, hN4]; decide
  exact FactorOrOrderWitness_factor_of_not_isSquare_neg_one hN1 hg0 hgN hnsq_neg hnsq_g
    (by omega) hw

/-- **Deterministic `PPP` witness for Blum integer factoring with a Jacobi-`-1` base**
([BureshOppenheim2006]; [Jerabek2016], Section 1, p. 380): for any Blum modulus `N = p * q`
(`p, q` primes with `p ≡ q ≡ 3 [MOD 4]`) and any base `0 < g < p * q` with
`jacobiSym (g : ℤ) (p * q) = -1`, every solution of `FactorOrOrderWitness (p * q, g)` encodes
`(true, p)` or `(true, q)`. -/
theorem FactorOrOrderWitness_factor_of_blum_jacobi {p q g : ℕ} {w : List Bool}
    (hp : p.Prime) (hq : q.Prime) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hg0 : 0 < g) (hgN : g < p * q) (hJ : jacobiSym (g : ℤ) (p * q) = -1)
    (hw : FactorOrOrderWitness (p * q, g) w) :
    w = encOrderWitness (true, p) ∨ w = encOrderWitness (true, q) := by
  have hN4 : p * q % 4 = 1 := by rw [Nat.mul_mod, hp3, hq3]
  have hN1 : 1 < p * q := by have := hp.two_le; have := hq.two_le; nlinarith
  obtain ⟨d, rfl, hd1, hdN, k, hk⟩ :=
    FactorOrOrderWitness_factor_of_dvd_prime_mod_four_eq_three hN4 hN1 hp hp3 (dvd_mul_right p q)
      hg0 hgN hJ hw
  have hk1 : 1 < k := by
    by_contra hle
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [omega; (rw [mul_one] at hk; omega)]
  rcases Cslib.Crypto.mul_eq_mul_primes_cases hp hq hd1 hk1 hk.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

end OrderFactorPPP

end Cslib.Complexity
