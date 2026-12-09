/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# ABY 2-party sharing types, bit-ring equivalence, and ripple-carry adder

Foundational definitions for the ABY mixed-protocol two-party computation framework of Demmler,
Schneider, and Zohner [DemmlerSchneiderZohner2015] (NDSS 2015, Sections III–IV, pp. 5–8):

* **Bit-string / ring equivalence (`bitsEquivZMod`):** identifies `BitString k` (LSB first, via
  `Cslib.BitString.equivFin`) with `ZMod (2 ^ k)`.
* **1-AND-gate ripple-carry adder (`fullAdderSum`, `fullAdderCarry`, `rippleCarry`, `rippleAdd`):**
  the Kolesnikov–Schneider [KolesnikovSchneider2008] full-adder carry `c ⊕ ((a ⊕ c) ∧ (b ⊕ c))`
  iterated over `k` bits, computing addition in `ZMod (2 ^ k)` (`bitsEquivZMod_rippleAdd`,
  `rippleAdd_bitsEquivZMod_symm`).
* **ABY two-party sharing structures (`AShare`, `BShare`, `YGarblerShare`, `YShare`):**
  - `AShare k` (Section III-A1, p. 5): additive shares `(share0, share1)` over `ZMod (2 ^ k)` with
    secret `share0 + share1`.
  - `BShare k` (Section III-B1, p. 6): XOR shares `(share0, share1)` in `BitString k` with secret
    `share0 + share1` (coordinatewise XOR via `BooleanRing Bool`).
  - `YShare k L` (Section III-C1, p. 6): point-and-permute Yao sharing where party `0` (garbler)
    holds independent per-wire keys and permutation bits (`YGarblerShare k L`) and party `1`
    (evaluator) holds `k` active labels `(key, colour) : L × Bool`, decoding via
    `Cslib.Crypto.Garbling.decode` (`YShare.secret`, `YShare.secret_of_valid`). Over uniform
    garbler material, the evaluator's active labels are uniform and independent of the secret
    (`activeLabels_uniform`).
* **Two-party coin helper (`TwoPartyCoins`, `twoPartyCoinsOf`, `sampleTwoPartyCoins`):** packages
  uniform coins for party `0` and trivial `Unit` coins for party `1`, shared by the ABY
  conversion protocols.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.bitsEquivZMod`: equivalence `BitString k ≃ ZMod (2 ^ k)`.
* `Cslib.Crypto.Protocols.MPC.ABY.fullAdderSum`,
  `Cslib.Crypto.Protocols.MPC.ABY.fullAdderCarry`,
  `Cslib.Crypto.Protocols.MPC.ABY.rippleCarry`,
  `Cslib.Crypto.Protocols.MPC.ABY.rippleAdd`: `k`-bit 1-AND-gate ripple-carry adder.
* `Cslib.Crypto.Protocols.MPC.ABY.AShare`, `Cslib.Crypto.Protocols.MPC.ABY.AShare.secret`,
  `Cslib.Crypto.Protocols.MPC.ABY.BShare`, `Cslib.Crypto.Protocols.MPC.ABY.BShare.secret`,
  `Cslib.Crypto.Protocols.MPC.ABY.YGarblerShare`,
  `Cslib.Crypto.Protocols.MPC.ABY.YGarblerShare.label`,
  `Cslib.Crypto.Protocols.MPC.ABY.YShare`, `Cslib.Crypto.Protocols.MPC.ABY.YShare.Valid`,
  `Cslib.Crypto.Protocols.MPC.ABY.YShare.secret`: ABY two-party sharing types.
* `Cslib.Crypto.Protocols.MPC.ABY.TwoPartyCoins`,
  `Cslib.Crypto.Protocols.MPC.ABY.twoPartyCoinsOf`,
  `Cslib.Crypto.Protocols.MPC.ABY.sampleTwoPartyCoins`,
  `Cslib.Crypto.Protocols.MPC.ABY.YaoPartyType`: protocol typing and coin helpers.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.bitsEquivZMod_eq_sum`,
  `Cslib.Crypto.Protocols.MPC.ABY.bitsEquivZMod_symm_apply`: binary digit formulas.
* `Cslib.Crypto.Protocols.MPC.ABY.bitsEquivZMod_rippleAdd`,
  `Cslib.Crypto.Protocols.MPC.ABY.rippleAdd_bitsEquivZMod_symm`: modular correctness of the
  `k`-bit ripple-carry adder.
* `Cslib.Crypto.Protocols.MPC.ABY.YShare.secret_of_valid`,
  `Cslib.Crypto.Protocols.MPC.ABY.activeLabels_uniform`: Yao colour-bit decoding and active-label
  uniformity.
* `Cslib.Crypto.Protocols.MPC.ABY.eval_pi_sampleTwoPartyCoins`,
  `Cslib.Crypto.Protocols.MPC.ABY.partyView_singleOracle_ext`,
  `Cslib.Crypto.Protocols.MPC.ABY.evalWith_singleOracleYao`: two-party coin and single-oracle
  protocol evaluation lemmas.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Section III (pp. 5–6).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Bit-string / `ZMod (2 ^ k)` Equivalence -/

/-- Equivalence between `k`-bit words (LSB first, via `BitString.equivFin`) and `ZMod (2 ^ k)`. -/
@[expose] def bitsEquivZMod (k : ℕ) : BitString k ≃ ZMod (2 ^ k) where
  toFun bits := ((BitString.equivFin k bits : ℕ) : ZMod (2 ^ k))
  invFun x := (BitString.equivFin k).symm ⟨x.val, x.val_lt⟩
  left_inv bits := by
    simp only [ZMod.val_natCast_of_lt (BitString.equivFin k bits).isLt, Fin.eta,
      Equiv.symm_apply_apply]
  right_inv x := by
    simp only [Equiv.apply_symm_apply, ZMod.natCast_zmod_val]

/-- `bitsEquivZMod k bits` equals the weighted binary sum `∑ j, if bits j then 2^j else 0`. -/
theorem bitsEquivZMod_eq_sum (k : ℕ) (bits : BitString k) :
    bitsEquivZMod k bits = ∑ j : Fin k, if bits j then (2 ^ j.val : ZMod (2 ^ k)) else 0 := by
  simp only [bitsEquivZMod, Equiv.coe_fn_mk, BitString.val_equivFin_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases bits j <;> simp

/-- Bit `j` of `(bitsEquivZMod k).symm x` is `x.val.testBit j`. -/
@[simp] theorem bitsEquivZMod_symm_apply (k : ℕ) (x : ZMod (2 ^ k)) (j : Fin k) :
    (bitsEquivZMod k).symm x j = x.val.testBit j.val :=
  BitString.equivFin_symm_apply ⟨x.val, x.val_lt⟩ j

/-! ### 1-AND-Gate Ripple-Carry Adder Circuit -/

/-- Full-adder sum bit `a ⊕ b ⊕ c`. -/
@[expose] def fullAdderSum (a b c : Bool) : Bool :=
  xor (xor a b) c

/-- Kolesnikov–Schneider 1-AND-gate full-adder carry bit `c ⊕ ((a ⊕ c) ∧ (b ⊕ c))`. -/
@[expose] def fullAdderCarry (a b c : Bool) : Bool :=
  xor c ((xor a c) && (xor b c))

/-- Carry into bit position `n` of the `k`-bit ripple-carry adder on `a, b : BitString k`. -/
@[expose] def rippleCarry {k : ℕ} (a b : BitString k) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    fullAdderCarry (if h : n < k then a ⟨n, h⟩ else false)
      (if h : n < k then b ⟨n, h⟩ else false) (rippleCarry a b n)

/-- `k`-bit ripple-carry adder circuit: bit `j` is `a j ⊕ b j ⊕ carry j`. -/
@[expose] def rippleAdd {k : ℕ} (a b : BitString k) : BitString k :=
  fun j => fullAdderSum (a j) (b j) (rippleCarry a b j.val)

private theorem rippleAdd_nat_aux {k : ℕ} (a b : BitString k) (n : ℕ) :
    (∑ i ∈ Finset.range n,
        if fullAdderSum (if h : i < k then a ⟨i, h⟩ else false)
          (if h : i < k then b ⟨i, h⟩ else false) (rippleCarry a b i) then 2 ^ i else 0) +
      (if rippleCarry a b n then 2 ^ n else 0) =
    (∑ i ∈ Finset.range n, if (if h : i < k then a ⟨i, h⟩ else false) then 2 ^ i else 0) +
      (∑ i ∈ Finset.range n, if (if h : i < k then b ⟨i, h⟩ else false) then 2 ^ i else 0) := by
  induction n with
  | zero => simp [rippleCarry]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    set an : Bool := if h : n < k then a ⟨n, h⟩ else false
    set bn : Bool := if h : n < k then b ⟨n, h⟩ else false
    have hstep :
        (if fullAdderSum an bn (rippleCarry a b n) then 2 ^ n else 0) +
          (if rippleCarry a b (n + 1) then 2 ^ (n + 1) else 0) =
        (if an then 2 ^ n else 0) + (if bn then 2 ^ n else 0) +
          (if rippleCarry a b n then 2 ^ n else 0) := by
      simp only [rippleCarry, pow_succ']
      change (if fullAdderSum an bn (rippleCarry a b n) then 2 ^ n else 0) +
          (if fullAdderCarry an bn (rippleCarry a b n) then 2 * 2 ^ n else 0) = _
      cases an <;> cases bn <;> cases rippleCarry a b n <;>
        simp [fullAdderSum, fullAdderCarry] <;> omega
    omega

private theorem sum_range_eq_val_equivFin {k : ℕ} (f : BitString k) (g : ℕ → Bool)
    (hfg : ∀ (i : ℕ) (h : i < k), g i = f ⟨i, h⟩) :
    (∑ i ∈ Finset.range k, if g i then 2 ^ i else 0) = (BitString.equivFin k f : ℕ) := by
  rw [BitString.val_equivFin_eq_sum]
  let term : ℕ → ℕ := fun i => if h : i < k then if f ⟨i, h⟩ then 2 ^ i else 0 else 0
  have hrew : (∑ j : Fin k, (f j).toNat * 2 ^ j.val) = ∑ j : Fin k, term j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [term, dite_eq_left j.isLt, Fin.eta]
    cases f j <;> simp
  rw [hrew, Fin.sum_univ_eq_sum_range term k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i < k := Finset.mem_range.mp hi
  simp only [term, dite_eq_left hik, hfg i hik]

/-- Correctness of the `k`-bit ripple-carry adder modulo `2 ^ k`. -/
theorem bitsEquivZMod_rippleAdd {k : ℕ} (a b : BitString k) :
    bitsEquivZMod k (rippleAdd a b) = bitsEquivZMod k a + bitsEquivZMod k b := by
  have haux := congrArg (Nat.cast (R := ZMod (2 ^ k))) (rippleAdd_nat_aux a b k)
  have hs1 := sum_range_eq_val_equivFin (rippleAdd a b)
    (fun i => fullAdderSum (if h : i < k then a ⟨i, h⟩ else false)
      (if h : i < k then b ⟨i, h⟩ else false) (rippleCarry a b i)) fun i hik => by
        simp only [rippleAdd, dite_eq_left hik]
  have hs2 := sum_range_eq_val_equivFin a (fun i => if h : i < k then a ⟨i, h⟩ else false)
    fun i hik => by simp only [dite_eq_left hik]
  have hs3 := sum_range_eq_val_equivFin b (fun i => if h : i < k then b ⟨i, h⟩ else false)
    fun i hik => by simp only [dite_eq_left hik]
  rw [hs1, hs2, hs3] at haux
  simp only [Nat.cast_add] at haux
  have hcarry : ((if rippleCarry a b k then 2 ^ k else 0 : ℕ) : ZMod (2 ^ k)) = 0 := by
    cases rippleCarry a b k <;> simp
  rw [hcarry, add_zero] at haux
  exact haux

/-- The `k`-bit ripple-carry adder on bit decompositions computes addition in `ZMod (2 ^ k)`. -/
theorem rippleAdd_bitsEquivZMod_symm {k : ℕ} (a b : ZMod (2 ^ k)) :
    rippleAdd ((bitsEquivZMod k).symm a) ((bitsEquivZMod k).symm b) =
      (bitsEquivZMod k).symm (a + b) := by
  apply (bitsEquivZMod k).injective
  rw [bitsEquivZMod_rippleAdd, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-! ### ABY Two-Party Sharing Types (`AShare`, `BShare`, `YShare`) -/

/-- Two-party ABY Arithmetic sharing over `ZMod (2 ^ k)` ([DemmlerSchneiderZohner2015],
Section III-A1, p. 5): `P₀` holds `share0`, `P₁` holds `share1`, and the secret is
`share0 + share1`. -/
@[ext] structure AShare (k : ℕ) where
  /-- Party `0`'s additive share. -/
  share0 : ZMod (2 ^ k)
  /-- Party `1`'s additive share. -/
  share1 : ZMod (2 ^ k)
  deriving DecidableEq

/-- Reconstructed secret `a.share0 + a.share1` of a two-party arithmetic share `AShare k`. -/
@[expose] def AShare.secret {k : ℕ} (a : AShare k) : ZMod (2 ^ k) :=
  a.share0 + a.share1

/-- Two-party ABY Boolean sharing of `k` bits ([DemmlerSchneiderZohner2015], Section III-B1, p. 6):
`P₀` holds `share0`, `P₁` holds `share1`, and the secret is `share0 + share1` (coordinatewise XOR).
-/
@[ext] structure BShare (k : ℕ) where
  /-- Party `0`'s Boolean share. -/
  share0 : BitString k
  /-- Party `1`'s Boolean share. -/
  share1 : BitString k
  deriving DecidableEq

/-- Reconstructed secret `b.share0 + b.share1` of a two-party Boolean share `BShare k`. -/
@[expose] def BShare.secret {k : ℕ} (b : BShare k) : BitString k :=
  b.share0 + b.share1

/-- Garbler (`P₀`) component of a two-party ABY Yao sharing on `k` wires with key space `L`
([DemmlerSchneiderZohner2015], Section III-C1, p. 6, instantiated with independent per-wire keys
and point-and-permute colour bits): for each wire `j : Fin k`, wire keys `key j b` and colour
permutation bit `perm j`. -/
@[ext] structure YGarblerShare (k : ℕ) (L : Type) where
  /-- Wire key for wire `j` and semantic bit `b`. -/
  key : Fin k → Bool → L
  /-- Point-and-permute colour permutation bit for wire `j`. -/
  perm : BitString k

/-- Point-and-permute wire label `(g.key j b, b + g.perm j)` for wire `j` and semantic bit `b`. -/
@[expose] def YGarblerShare.label {k : ℕ} {L : Type}
    (g : YGarblerShare k L) (j : Fin k) (b : Bool) : L × Bool :=
  (g.key j b, b + g.perm j)

noncomputable instance instFintypeYGarblerShare (k : ℕ) (L : Type) [Fintype L] :
    Fintype (YGarblerShare k L) :=
  Fintype.ofEquiv ((Fin k → Bool → L) × BitString k)
    { toFun p := ⟨p.1, p.2⟩
      invFun g := (g.key, g.perm)
      left_inv _ := rfl
      right_inv _ := rfl }

instance instNonemptyYGarblerShare (k : ℕ) (L : Type) [Nonempty L] :
    Nonempty (YGarblerShare k L) :=
  ⟨⟨fun _ _ => Classical.arbitrary L, fun _ => false⟩⟩

/-- Two-party ABY Yao sharing on `k` wires: `P₀` holds garbler keys and permutation bits `garbler`,
and `P₁` holds the `k` active point-and-permute wire labels `active`. -/
@[ext] structure YShare (k : ℕ) (L : Type) where
  /-- Garbler (`P₀`) wire keys and permutation bits. -/
  garbler : YGarblerShare k L
  /-- Evaluator (`P₁`) active wire labels `(key, colour)`. -/
  active : Fin k → L × Bool

/-- Validity invariant of a `YShare k L` encoding `x : BitString k`: each active wire label equals
the garbler's wire label `y.garbler.label j (x j)`. -/
@[expose] def YShare.Valid {k : ℕ} {L : Type} (y : YShare k L) (x : BitString k) : Prop :=
  ∀ j : Fin k, y.active j = y.garbler.label j (x j)

/-- Semantic bit vector decoded from `P₀`'s permutation bits and `P₁`'s active colour bits via
`Cslib.Crypto.Garbling.decode`. -/
@[expose] def YShare.secret {k : ℕ} {L : Type} (y : YShare k L) : BitString k :=
  Garbling.decode y.garbler.perm y.active

/-- On any valid `YShare k L` encoding `x`, colour-bit decoding recovers `x` exactly. -/
theorem YShare.secret_of_valid {k : ℕ} {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) : y.secret = x := by
  ext j
  simp only [YShare.secret, Garbling.decode, hv j, YGarblerShare.label]
  cases y.garbler.perm j <;> cases x j <;> rfl

/-- Over uniform garbler keys and permutation bits, the evaluator's active labels are uniformly
distributed on `Fin k → L × Bool` and statistically independent of `x`. -/
theorem activeLabels_uniform {k : ℕ} {L : Type} [Fintype L] [Nonempty L] (x : BitString k) :
    (PMF.uniformOfFintype (YGarblerShare k L)).map (fun g j => g.label j (x j)) =
      PMF.uniformOfFintype (Fin k → L × Bool) := by
  classical
  let e : YGarblerShare k L ≃ ((Fin k → L × Bool) × (Fin k → L)) :=
    { toFun g := (fun j => g.label j (x j), fun j => g.key j (!(x j)))
      invFun p :=
        { key j b := if b = x j then (p.1 j).1 else p.2 j
          perm j := (p.1 j).2 + x j }
      left_inv g := by
        ext j b
        · simp only [YGarblerShare.label]
          cases hxj : x j <;> cases b <;> rfl
        · simp only [YGarblerShare.label]
          cases g.perm j <;> cases x j <;> rfl
      right_inv p := by
        refine Prod.ext (funext fun j => Prod.ext ?_ ?_) (funext fun j => ?_)
        · simp only [YGarblerShare.label, ↓reduceIte]
        · simp only [YGarblerShare.label]
          cases (p.1 j).2 <;> cases x j <;> rfl
        · cases hxj : x j <;> simp [hxj] }
  have hcomp : (fun g : YGarblerShare k L => fun j => g.label j (x j)) = Prod.fst ∘ e := rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, PMF.uniformOfFintype_prod_map_fst]

/-! ### Shared Two-Party Protocol Typing and Coin Helpers -/

/-- Per-party view of a `YShare k L`: party `0` holds `YGarblerShare k L` and party `1` holds
active wire labels `Fin k → L × Bool`. -/
@[expose, reducible] def YaoPartyType (k : ℕ) (L : Type) : Fin 2 → Type :=
  Fin.cases (YGarblerShare k L) (fun _ => Fin k → L × Bool)

/-- Standard two-party coin family: party `0` draws from `C` and party `1` uses `Unit`. -/
@[expose, reducible] def TwoPartyCoins (C : Type) : Fin 2 → Type :=
  Fin.cases C (fun _ => Unit)

/-- Package party `0`'s coin `c₀ : C` and party `1`'s trivial coin `()` into `TwoPartyCoins C`. -/
@[expose] def twoPartyCoinsOf {C : Type} (c₀ : C) (i : Fin 2) : TwoPartyCoins C i :=
  Fin.cases c₀ (fun _ => ()) i

/-- Standard two-party coin sampler: `P₀` samples uniformly from `C`, `P₁` uses `()`. -/
noncomputable def sampleTwoPartyCoins (C : Type) [Fintype C] [Nonempty C] (i : Fin 2) :
    ProbComp (TwoPartyCoins C i) :=
  Fin.cases (ProbComp.uniform C) (fun _ => pure ()) i

private instance instFintypeTwoPartyCoins (C : Type) [Fintype C] (i : Fin 2) :
    Fintype (TwoPartyCoins C i) :=
  Fin.cases (inferInstanceAs (Fintype C)) (fun _ => inferInstanceAs (Fintype Unit)) i

/-- Evaluating the product coin sampler `OracleComp.pi (sampleTwoPartyCoins C)` is pushing the
uniform distribution on `C` forward along `twoPartyCoinsOf`. -/
theorem eval_pi_sampleTwoPartyCoins {C : Type} [Fintype C] [Nonempty C] :
    ProbComp.eval (OracleComp.pi (sampleTwoPartyCoins C)) =
      (PMF.uniformOfFintype C).map twoPartyCoinsOf := by
  ext r
  rw [ProbComp.eval_pi, PMF.pi_apply, Fin.prod_univ_two, PMF.map_apply]
  have hr : r = twoPartyCoinsOf (r 0) := by
    ext i
    match i with
    | 0 => rfl
    | 1 => rfl
  have h0 : ProbComp.eval (sampleTwoPartyCoins C 0) (r 0) = PMF.uniformOfFintype C (r 0) :=
    congrFun (congrArg DFunLike.coe (ProbComp.eval_uniform (α := C))) (r 0)
  have h1 : ProbComp.eval (sampleTwoPartyCoins C 1) (r 1) = 1 :=
    PMF.pure_apply_self ()
  rw [h0, h1, mul_one, tsum_fintype]
  refine ((Finset.sum_eq_single (r 0) (fun c _ hc => ?_)
    (fun h => (h (Finset.mem_univ _)).elim)).trans ?_).symm
  · exact ite_eq_right fun h => hc (congrFun h 0).symm
  · exact ite_eq_left hr

/-- Extensionality for `PartyView` on a one-round oracle schedule `[.oracle op emb]`. -/
theorem partyView_singleOracle_ext {spec : MultiOracleSpec} {op : spec.Op}
    {emb : Fin (spec.arity op) ↪ Fin 2} {In Coins : Fin 2 → Type} {i : Fin 2}
    {v₁ v₂ : PartyView In Coins [.oracle op emb] i}
    (hin : v₁.input = v₂.input) (hcoins : v₁.coins = v₂.coins)
    (hrecv : ∀ s (h : emb s = i), v₁.received.fst s h = v₂.received.fst s h) :
    v₁ = v₂ :=
  PartyView.ext hin hcoins (Prod.ext (Round.received_oracle_ext hrecv) rfl)

/-- Common evaluation bridge for a one-round two-party Yao-output protocol whose single oracle
call delivers `Unit` to `P₀` (garbler, coins `g : YGarblerShare k L`) and active labels
`fun j => g.label j (secret j)` to `P₁` (evaluator, `Unit` coins). -/
theorem evalWith_singleOracleYao {k : ℕ} {L : Type} [Fintype L] [Nonempty L]
    {spec : MultiOracleSpec} {op : spec.Op} {emb : Fin (spec.arity op) ↪ Fin 2}
    {In : Fin 2 → Type} (W : MultiOracleWorld spec)
    (proto : Protocol 2 spec [.oracle op emb] In (TwoPartyCoins (YGarblerShare k L))
      (YaoPartyType k L))
    (query : (s : Fin (spec.arity op)) →
      In (emb s) × TwoPartyCoins (YGarblerShare k L) (emb s) → spec.Query op s)
    (output : (i : Fin 2) → (In i × TwoPartyCoins (YGarblerShare k L) i) ×
      (Round.oracle (spec := spec) op emb).Received i → YaoPartyType k L i)
    (hcoins : proto.sampleCoins = sampleTwoPartyCoins (YGarblerShare k L))
    (hsteps : proto.steps = .oracle query (.done output))
    (ans : ((s : Fin (spec.arity op)) → spec.Query op s) →
      (s : Fin (spec.arity op)) → spec.Answer op s)
    (hW : ∀ q, W op q = pure (ans q))
    (secret : ((i : Fin 2) → In i) → BitString k)
    (viewOf : (i : Fin 2) → In i → YaoPartyType k L i →
      PartyView In (TwoPartyCoins (YGarblerShare k L)) [.oracle op emb] i)
    (x : (i : Fin 2) → In i)
    (hview : ∀ g i,
      ({ input := x i
         coins := twoPartyCoinsOf g i
         received := (Round.deliverOracle emb
           (ans fun s => query s (x (emb s), twoPartyCoinsOf g (emb s))) i, ()) } :
        PartyView In (TwoPartyCoins (YGarblerShare k L)) [.oracle op emb] i) =
      viewOf i (x i) (Fin.cases g (fun _ j => g.label j (secret x j)) i))
    (hout : ∀ g i,
      proto.outputOfView i
        { input := x i
          coins := twoPartyCoinsOf g i
          received := (Round.deliverOracle emb
            (ans fun s => query s (x (emb s), twoPartyCoinsOf g (emb s))) i, ()) } =
      Fin.cases g (fun _ j => g.label j (secret x j)) i) :
    proto.evalWith W x =
      (ProbComp.eval (do
        let g ← ProbComp.uniform (YGarblerShare k L)
        return Fin.cases g (fun _ j => g.label j (secret x j)))).map fun y =>
          (fun i => viewOf i (x i) (y i), y) := by
  rw [Protocol.evalWith_eq, hcoins, hsteps, eval_pi_sampleTwoPartyCoins]
  simp only [pmf_norm, hW, Steps.evalWith_oracle, Steps.evalWith_done, ProbComp.eval_uniform]
  change (PMF.uniformOfFintype (YGarblerShare k L)).map _ =
    (PMF.uniformOfFintype (YGarblerShare k L)).map _
  refine congrArg (PMF.map · (PMF.uniformOfFintype (YGarblerShare k L))) (funext fun g => ?_)
  exact Prod.ext (funext (hview g)) (funext (hout g))

end Cslib.Crypto.Protocols.MPC.ABY
