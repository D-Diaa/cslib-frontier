/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Basic
public import CslibFrontier.Crypto.Primitives.Hash.Sponge
public import CslibFrontier.Languages.Probabilistic.RandomPermutation

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
# Sponge Indifferentiability Foundations

This module sets up the core definitions and structural bridges for the indifferentiability proofs
of the sponge construction over a random transformation (`spongeRFConstruction`, `simSpongeRF`)
and a random permutation (`spongeRPConstruction`, `simSpongeRP`), after
[BertoniDaemenPeetersVanAssche2008].

Unlike Merkle–Damgård, the sponge construction does **not** require prefix-free padding: any
injective nonempty padding whose final block is nonzero (`IsSpongePadding`) suffices, including
the standard non-prefix-free `pad10*` rule (`Cslib.BitString.pad10star`).

## Scope

* **Citation status (unregistered helper module):** `[BertoniDaemenPeetersVanAssche2008]` is
  cited as background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.IsSpongePadding`, `Cslib.Crypto.spongeStripZeros`, `Cslib.Crypto.spongeDecodePos`:
  sponge-compliant padding and unique `(message, squeezeIndex)` decoding.
* `Cslib.Crypto.spongePad10Star`, `Cslib.Crypto.spongeUnpad10Star`: `pad10*` padding and its exact
  computable partial decoder.
* `Cslib.Crypto.spongeRFConstruction`, `Cslib.Crypto.spongeRPConstruction`,
  `Cslib.Crypto.spongeEval`: oracle and functional multi-block sponge constructions bridged to
  `Cslib.Crypto.Sponge.hashBlocks` and `Cslib.Crypto.Sponge.hash`.
* `Cslib.Crypto.SpongeIndiffSimState`, `Cslib.Crypto.simSpongeRF`, `Cslib.Crypto.simSpongeRP`:
  explicit capacity-tree simulators.
* `Cslib.Crypto.spongeCompleteCache`: per-block lazy random-oracle completion used to couple
  multi-block squeezing with `indiffLazyUniformRO M (Fin (k + 1) → R)`.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

/-! ### Sponge-compliant padding and trailing-zero stripping -/

/-- Sponge-compliant padding (after [BertoniDaemenPeetersVanAssche2008]): every padded block
sequence is nonempty,
distinct messages have distinct padded block sequences, and the final block is nonzero so that
appending zero blocks during multi-block squeezing never collides with another padded message.
Notably, `pad` need **not** be prefix-free. -/
structure IsSpongePadding {M R : Type} [Zero R] (pad : M → List R) : Prop where
  /-- Every padded message has at least one block. -/
  ne_nil : ∀ m, pad m ≠ []
  /-- Distinct messages have distinct padded block sequences. -/
  injective : Function.Injective pad
  /-- The last block of every padded message is nonzero. -/
  last_ne_zero : ∀ m, (pad m).getLast (ne_nil m) ≠ 0

/-- Strip leading zeros from a list, returning the remainder and count stripped. -/
@[expose] def spongeDropLeadingZeros {R : Type} [Zero R] [DecidableEq R] : List R → List R × ℕ
  | [] => ([], 0)
  | x :: xs =>
    if x = 0 then
      let p := spongeDropLeadingZeros xs
      (p.1, p.2 + 1)
    else (x :: xs, 0)

/-- Strip trailing zero blocks from `blks`, returning `(core, j)` with
`core ++ List.replicate j 0 = blks`. -/
@[expose] def spongeStripZeros {R : Type} [Zero R] [DecidableEq R] (blks : List R) : List R × ℕ :=
  let p := spongeDropLeadingZeros blks.reverse
  (p.1.reverse, p.2)

private theorem spongeDropLeadingZeros_reconstruct {R : Type} [Zero R] [DecidableEq R]
    (l : List R) :
    List.replicate (spongeDropLeadingZeros l).2 0 ++ (spongeDropLeadingZeros l).1 = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold spongeDropLeadingZeros
    split_ifs with hx
    · subst hx; simp [List.replicate_succ, ih]
    · simp

private theorem spongeDropLeadingZeros_replicate {R : Type} [Zero R] [DecidableEq R]
    (j : ℕ) (r : List R) (hr : ∀ h : r ≠ [], r.head h ≠ 0) :
    spongeDropLeadingZeros (List.replicate j 0 ++ r) = (r, j) := by
  induction j with
  | zero =>
    cases r with
    | nil => rfl
    | cons x xs =>
      have hx : x ≠ 0 := hr (by simp)
      simp [spongeDropLeadingZeros, hx]
  | succ j ih =>
    simp [List.replicate_succ, spongeDropLeadingZeros, ih]

theorem spongeStripZeros_reconstruct {R : Type} [Zero R] [DecidableEq R] (blks : List R) :
    (spongeStripZeros blks).1 ++ List.replicate (spongeStripZeros blks).2 0 = blks := by
  have h := congrArg List.reverse (spongeDropLeadingZeros_reconstruct blks.reverse)
  simpa [spongeStripZeros, List.reverse_append, List.reverse_replicate] using h

theorem spongeStripZeros_append_replicate {R : Type} [Zero R] [DecidableEq R]
    (core : List R) (hne : core ≠ []) (hlast : core.getLast hne ≠ 0) (j : ℕ) :
    spongeStripZeros (core ++ List.replicate j 0) = (core, j) := by
  unfold spongeStripZeros
  rw [List.reverse_append, List.reverse_replicate]
  have hhead : ∀ h : core.reverse ≠ [], core.reverse.head h ≠ 0 := by
    intro h; rw [List.head_reverse]; exact hlast
  rw [spongeDropLeadingZeros_replicate j core.reverse hhead]
  simp

/-- Decode a block path `blks` into a `(message, squeezeIndex)` pair when `blks` equals
`pad m ++ List.replicate j.val 0` for `j : Fin (k + 1)`. -/
@[expose] def spongeDecodePos {M R : Type} [Zero R] [DecidableEq R]
    (k : ℕ) (padInv : List R → Option M) (blks : List R) : Option (M × Fin (k + 1)) :=
  let p := spongeStripZeros blks
  if hj : p.2 < k + 1 then
    (padInv p.1).map fun m => (m, ⟨p.2, hj⟩)
  else none

theorem spongeDecodePos_eq_some_iff {M R : Type} [Zero R] [DecidableEq R]
    {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (k : ℕ) (blks : List R) (m : M) (j : Fin (k + 1)) :
    spongeDecodePos k padInv blks = some (m, j) ↔ blks = pad m ++ List.replicate j.val 0 := by
  constructor
  · intro h
    unfold spongeDecodePos at h; dsimp only at h
    split_ifs at h with hj
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨m', hm', rfl, hj'⟩ := h
      have hcore : pad m' = (spongeStripZeros blks).1 := (hpadInv _ _).mp hm'
      have hjval : j.val = (spongeStripZeros blks).2 := congrArg Fin.val hj'.symm
      rw [hcore, hjval, spongeStripZeros_reconstruct]
  · intro h
    subst h
    have hs :=
      spongeStripZeros_append_replicate (pad m) (hpad.ne_nil m) (hpad.last_ne_zero m) j.val
    simp [spongeDecodePos, hs, j.isLt, (hpadInv _ _).mpr rfl]

theorem spongePad_replicate_inj {M R : Type} [Zero R]
    {pad : M → List R} (hpad : IsSpongePadding pad) {m₁ m₂ : M} {j₁ j₂ : ℕ}
    (h : pad m₁ ++ List.replicate j₁ 0 = pad m₂ ++ List.replicate j₂ 0) :
    m₁ = m₂ ∧ j₁ = j₂ := by
  classical
  have h1 := spongeStripZeros_append_replicate (pad m₁) (hpad.ne_nil m₁) (hpad.last_ne_zero m₁) j₁
  have h2 := spongeStripZeros_append_replicate (pad m₂) (hpad.ne_nil m₂) (hpad.last_ne_zero m₂) j₂
  rw [h] at h1
  have hpair := h1.symm.trans h2
  exact ⟨hpad.injective (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2⟩

/-! ### `pad10*` is sponge-compliant and computably decodable -/

/-- The `pad10*` block-padding function `msg ↦ toBlocks r (pad10star r msg)`. -/
@[expose] def spongePad10Star (r : ℕ) (msg : List Bool) : List (BitString r) :=
  BitString.toBlocks r (BitString.pad10star r msg)

/-- `pad10*` satisfies `IsSpongePadding` for every positive rate `r > 0`. -/
theorem isSpongePadding_pad10star {r : ℕ} (hr : 0 < r) : IsSpongePadding (spongePad10Star r) where
  ne_nil := BitString.toBlocks_pad10star_ne_nil hr
  injective := BitString.toBlocks_pad10star_injective hr
  last_ne_zero msg hzero := by
    dsimp only [spongePad10Star] at hzero
    have hidx : msg.length / r < (BitString.pad10star r msg).length / r := by
      rw [BitString.length_pad10star_div hr]; omega
    have hlast_eq : (BitString.toBlocks r (BitString.pad10star r msg)).getLast
        (BitString.toBlocks_pad10star_ne_nil hr msg) =
        (BitString.padBlocks r (BitString.pad10star r msg).length
          (BitString.pad10star r msg))[msg.length / r]'(by simpa using hidx) := by
      rw [List.getLast_eq_getElem]; congr 1
      simp [BitString.length_pad10star_div hr]
    have hbit := congrFun (hlast_eq.symm.trans hzero) ⟨msg.length % r, Nat.mod_lt _ hr⟩
    rw [BitString.padBlocks_getElem_apply r _ _ _ hidx] at hbit
    have hpos : msg.length / r * r + msg.length % r = msg.length := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod msg.length r
    rw [hpos, BitString.getD_pad10star, List.getD_eq_getElem?_getD] at hbit
    simp at hbit

/-- Exact computable partial inverse to `spongePad10Star r`. -/
@[expose] def spongeUnpad10Star (r : ℕ) (blks : List (BitString r)) : Option (List Bool) :=
  let bits := blks.flatMap List.ofFn
  match bits.reverse.dropWhile (fun b => !b) with
  | true :: revMsg =>
    let msg := revMsg.reverse
    if blks = spongePad10Star r msg then some msg else none
  | _ => none

private theorem dropWhile_not_replicate_false (k : ℕ) (xs : List Bool) :
    (List.replicate k false ++ true :: xs).dropWhile (fun b => !b) = true :: xs := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem spongeUnpad10Star_eq_some_iff {r : ℕ} (hr : 0 < r) (blks : List (BitString r))
    (msg : List Bool) :
    spongeUnpad10Star r blks = some msg ↔ spongePad10Star r msg = blks := by
  constructor
  · intro h
    unfold spongeUnpad10Star at h; dsimp only at h
    cases hdw : (blks.flatMap List.ofFn).reverse.dropWhile (fun b => !b) with
    | nil => simp [hdw] at h
    | cons b revMsg =>
      cases b with
      | false => simp [hdw] at h
      | true =>
        simp only [hdw] at h
        split_ifs at h with heq
        · simp only [Option.some.injEq] at h; subst h; exact heq.symm
  · intro h; subst h
    unfold spongeUnpad10Star; dsimp only
    have hflat : (spongePad10Star r msg).flatMap List.ofFn = BitString.pad10star r msg :=
      BitString.flatMap_ofFn_toBlocks (BitString.dvd_length_pad10star hr msg)
    rw [hflat, BitString.pad10star, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.append_assoc, List.singleton_append, dropWhile_not_replicate_false]
    simp

/-! ### Oracle sponge constructions and bridge to `Cslib.Crypto.Sponge` -/

/-- Oracle-level sponge absorbing phase starting from state `st` over block list `bs`. -/
@[expose] def spongeAbsorbOracle {R C : Type} [AddGroup R] [Zero C] :
    R × C → List R → OracleComp (fun _ : R × C => R × C) (R × C)
  | st, [] => pure st
  | st, b :: bs => do
    let st' ← OracleComp.query (st.1 + b, st.2)
    spongeAbsorbOracle st' bs

/-- Oracle-level sponge squeezing phase emitting `k + 1` rate blocks (`k` oracle calls). -/
@[expose] def spongeSqueezeOracle {R C : Type} :
    (k : ℕ) → R × C → OracleComp (fun _ : R × C => R × C) (Fin (k + 1) → R)
  | 0, st => pure fun _ => st.1
  | k + 1, st => do
    let st' ← OracleComp.query st
    let rest ← spongeSqueezeOracle k st'
    pure (Fin.cons st.1 rest)

/-- Functional multi-block sponge squeeze returning `Fin (k + 1) → R`. -/
@[expose] def spongeSqueezeEval {R C : Type} (f : R × C → R × C) :
    (k : ℕ) → R × C → Fin (k + 1) → R
  | 0, st => fun _ => st.1
  | k + 1, st => Fin.cons st.1 (spongeSqueezeEval f k (f st))

/-- Functional sponge hash emitting `k + 1` rate blocks. -/
@[expose] def spongeEval {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) : Fin (k + 1) → R :=
  spongeSqueezeEval f k (Cslib.Crypto.Sponge.absorb f (pad m))

theorem interpret_spongeAbsorbOracle_pure {R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (st : R × C) (bs : List R) :
    interpret (fun p => PMF.pure (f p)) (spongeAbsorbOracle st bs) =
      PMF.pure (bs.foldl (absorbStep f) st) := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
    simp only [spongeAbsorbOracle, List.foldl_cons, absorbStep, interpret_bind, interpret_query,
      PMF.monad_bind_eq_bind, PMF.pure_bind, ih]

theorem interpret_spongeSqueezeOracle_pure {R C : Type} (f : R × C → R × C) (k : ℕ) (st : R × C) :
    interpret (fun p => PMF.pure (f p)) (spongeSqueezeOracle k st) =
      PMF.pure (spongeSqueezeEval f k st) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [spongeSqueezeOracle, spongeSqueezeEval, interpret_bind, interpret_query,
      interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, ih]

theorem spongeSqueezeEval_eq_foldl_zeros {R C : Type} [AddGroup R]
    (f : R × C → R × C) (k : ℕ) (st : R × C) (j : Fin (k + 1)) :
    spongeSqueezeEval f k st j = ((List.replicate j.val (0 : R)).foldl (absorbStep f) st).1 := by
  induction k generalizing st with
  | zero =>
    obtain ⟨jv, hjv⟩ := j
    obtain rfl : jv = 0 := by omega
    rfl
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i
      simp only [spongeSqueezeEval, Fin.cons_succ, Fin.val_succ, List.replicate_succ,
        List.foldl_cons, absorbStep, add_zero, ih (f st) i]

/-- Each coordinate `j` of `spongeEval f pad k m` is the rate output after absorbing `pad m`
followed by `j` zero blocks. -/
theorem spongeEval_eq_absorb_fst {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) (j : Fin (k + 1)) :
    spongeEval f pad k m j = (absorb f (pad m ++ List.replicate j.val 0)).1 := by
  rw [spongeEval, spongeSqueezeEval_eq_foldl_zeros, absorb_append]

/-- Bridge between `spongeEval` and `Cslib.Crypto.Sponge.hashBlocks`. -/
theorem list_ofFn_spongeEval_eq_hashBlocks {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) :
    List.ofFn (spongeEval f pad k m) = hashBlocks f Prod.fst (k + 1) (pad m) := by
  have hsq : ∀ (n : ℕ) (st : R × C),
      List.ofFn (spongeSqueezeEval f n st) = squeeze f Prod.fst (n + 1) st := by
    intro n; induction n with
    | zero => intro st; simp [spongeSqueezeEval, squeeze]
    | succ n ih =>
      intro st
      rw [spongeSqueezeEval, squeeze, List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, ih]
  exact hsq k (absorb f (pad m))

/-- Bridge between `spongeEval` with `spongePad10Star` and `Cslib.Crypto.Sponge.hash`. -/
theorem list_ofFn_spongeEval_pad10star_eq_hash {r c : ℕ}
    (f : BitString r × BitString c → BitString r × BitString c) (k : ℕ) (msg : List Bool) :
    List.ofFn (spongeEval f (spongePad10Star r) k msg) =
      Cslib.Crypto.Sponge.hash f Prod.fst (k + 1) msg :=
  list_ofFn_spongeEval_eq_hashBlocks f (spongePad10Star r) k msg

/-- Sponge construction over a random transformation `f : R × C → R × C` emitting `k + 1` rate
blocks. -/
@[expose] def spongeRFConstruction {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) : IndiffConstruction M (Fin (k + 1) → R) (R × C) (R × C) :=
  fun m => do
    let st ← spongeAbsorbOracle (0, 0) (pad m)
    spongeSqueezeOracle k st

/-- Sponge construction over an invertible random permutation `PermQuery (R × C)` emitting `k + 1`
rate blocks (using only forward permutation queries). -/
@[expose] def spongeRPConstruction {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) :
    IndiffConstruction M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C) :=
  fun m => liftForward (spongeRFConstruction pad k m)

theorem interpret_spongeRFConstruction_pure {M R C : Type} [AddGroup R] [Zero C]
    (f : R × C → R × C) (pad : M → List R) (k : ℕ) (m : M) :
    interpret (fun p => PMF.pure (f p)) (spongeRFConstruction pad k m) =
      PMF.pure (spongeEval f pad k m) := by
  simp only [spongeRFConstruction, interpret_bind, interpret_spongeAbsorbOracle_pure,
    PMF.monad_bind_eq_bind, PMF.pure_bind, interpret_spongeSqueezeOracle_pure]
  rfl

theorem interpret_spongeRPConstruction_pure {M R C : Type} [AddGroup R] [Zero C]
    (eval : PermQuery (R × C) → R × C) (pad : M → List R) (k : ℕ) (m : M) :
    interpret (fun q => PMF.pure (eval q)) (spongeRPConstruction pad k m) =
      PMF.pure (spongeEval (fun x => eval (.forward x)) pad k m) := by
  simp only [spongeRPConstruction, liftForward, interpret_interpret, interpret_query]
  exact interpret_spongeRFConstruction_pure (fun x => eval (.forward x)) pad k m

/-- Primitive-call cost model for Sponge RF: each `H(m)` costs `(pad m).length + k` calls,
and each direct `P(x)` call costs `1`. -/
@[expose] def spongeRFCost {M R C : Type} (pad : M → List R) (k : ℕ) : M ⊕ (R × C) → ℕ
  | .inl m => (pad m).length + k
  | .inr _ => 1

/-- Primitive-call cost model for Sponge RP: each `H(m)` costs `(pad m).length + k` calls,
and each direct `P(.forward x)` or `P(.inverse y)` call costs `1`. -/
@[expose] def spongeRPCost {M R C : Type} (pad : M → List R) (k : ℕ) :
    M ⊕ PermQuery (R × C) → ℕ
  | .inl m => (pad m).length + k
  | .inr _ => 1

/-- Lift a forward-only Sponge RF distinguisher into a bidirectional Sponge RP distinguisher by
routing every primitive query `x` through `.forward x`. -/
@[expose] def spongeLiftRF {M R C : Type} {k : ℕ}
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    ProbOracleComp (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
  interpret (fun q : ℕ ⊕ (M ⊕ (R × C)) =>
    match q with
    | .inl n => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (.inl n)
    | .inr (.inl m) => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (.inr (.inl m))
    | .inr (.inr x) => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)))
        (.inr (.inr (.forward x)))) D

theorem spongeLiftRF_no_inverse {M R C : Type} {k : ℕ}
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    QueriesSatisfy
      (fun q : ℕ ⊕ (M ⊕ PermQuery (R × C)) =>
        match q with | .inr (.inr (.inverse _)) => False | _ => True)
      (spongeLiftRF D) := by
  induction D using OracleComp.induction with
  | pure a =>
    rw [spongeLiftRF, interpret_pure]; exact QueriesSatisfy.pure _
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, spongeLiftRF, interpret_bind, interpret_query]
    rcases q with n | (m | x) <;>
      exact QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun a => by simpa [spongeLiftRF] using ih a⟩

theorem costBounded_spongeLiftRF {M R C : Type} {pad : M → List R} {k Q : ℕ}
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)}
    (hQ : D.CostBounded (spongeRFCost pad k) Q) :
    IndiffDistinguisher.CostBounded (spongeRPCost pad k) (spongeLiftRF D) Q := by
  induction hQ with
  | pure a n =>
    rw [spongeLiftRF, interpret_pure]; exact IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
    rw [spongeLiftRF, interpret_bind, interpret_query]
    rcases q with r | (m | x)
    · exact IsCostBounded.liftBind (Sum.inl r) _ n ih
    · exact IsCostBounded.liftBind (Sum.inr (Sum.inl m)) _ n ih
    · exact IsCostBounded.liftBind (Sum.inr (Sum.inr (PermQuery.forward x))) _ n ih

theorem indiffRealFixed_spongeLiftRF {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) (f : R × C → R × C) (eval : PermQuery (R × C) → R × C)
    (heval : ∀ x, eval (.forward x) = f x)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    indiffRealFixed (spongeRPConstruction pad k) eval (spongeLiftRF D) =
      indiffRealFixed (spongeRFConstruction pad k) f D := by
  unfold indiffRealFixed spongeLiftRF
  rw [interpret_interpret]
  congr 1; funext q
  rcases q with n | (m | x)
  · simp [sumHandler]
  · simp only [interpret_query]
    dsimp only [sumHandler]
    rw [interpret_spongeRPConstruction_pure, interpret_spongeRFConstruction_pure]
    have hf : (fun x => eval (.forward x)) = f := funext heval
    rw [hf]
  · simp only [interpret_query]
    dsimp only [sumHandler]
    rw [heval]

/-! ### Explicit capacity-tree sponge simulators (`simSpongeRF` and `simSpongeRP`) -/

/-- State of the sponge indifferentiability simulator: recorded primitive table `table` and
partial capacity map `capTree` assigning `(rate, absorbedBlocks)` to reachable capacities. -/
structure SpongeIndiffSimState (R C : Type) where
  /-- Recorded input-output pairs of the underlying transformation / permutation. -/
  table : List ((R × C) × (R × C))
  /-- For each reachable capacity `c`, the unique `(rate, blockPath)` reaching it. -/
  capTree : C → Option (R × List R)

/-- Update `capTree` upon recording a fresh transition with output `y` along path `blks`. -/
@[expose] def spongeUpdateCapTree {R C : Type} [DecidableEq C]
    (capTree : C → Option (R × List R)) (y : R × C) (blks : List R) : C → Option (R × List R) :=
  match capTree y.2 with
  | some _ => capTree
  | none => Function.update capTree y.2 (some (y.1, blks))

/-- Forward transition shared by `simSpongeRF` and `simSpongeRP`: on a fresh input `x`, if
`capTree x.2 = some (prevR, pref)` and `pref ++ [-prevR + x.1]` decodes to `(m, j)`, query `F(m)`
for the rate part `y_r` while sampling the capacity part `y_c ← U_C` freshly and independently;
otherwise sample `(y_r, y_c) ← U_R × U_C`. -/
@[expose] noncomputable def simSpongeForward {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeIndiffSimState R C) :
    ProbOracleComp (fun _ : M => Fin (k + 1) → R) ((R × C) × SpongeIndiffSimState R C) :=
  match st.table.lookup x with
  | some y => pure (y, st)
  | none =>
    match st.capTree x.2 with
    | some (prevR, pref) =>
      let blks := pref ++ [-prevR + x.1]
      match spongeDecodePos k padInv blks with
      | some (m, j) => do
        let d ← ProbOracleComp.query (spec := fun _ : M => Fin (k + 1) → R) m
        let yc ← ProbOracleComp.sample (ProbComp.uniform C)
        let y : R × C := (d j, yc)
        pure (y, ⟨(x, y) :: st.table, spongeUpdateCapTree st.capTree y blks⟩)
      | none => do
        let yr ← ProbOracleComp.sample (ProbComp.uniform R)
        let yc ← ProbOracleComp.sample (ProbComp.uniform C)
        let y : R × C := (yr, yc)
        pure (y, ⟨(x, y) :: st.table, spongeUpdateCapTree st.capTree y blks⟩)
    | none => do
      let yr ← ProbOracleComp.sample (ProbComp.uniform R)
      let yc ← ProbOracleComp.sample (ProbComp.uniform C)
      let y : R × C := (yr, yc)
      pure (y, ⟨(x, y) :: st.table, st.capTree⟩)

/-- Explicit simulator for Sponge over a random transformation (step after
[BertoniDaemenPeetersVanAssche2008]; unregistered). -/
@[expose] noncomputable def simSpongeRF {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    IndiffSimulator M (Fin (k + 1) → R) (R × C) (R × C) where
  State := SpongeIndiffSimState R C
  init := ⟨[], fun c => if c = 0 then some (0, []) else none⟩
  sim := simSpongeForward k padInv

/-- Explicit simulator for Sponge over a random permutation (step after
[BertoniDaemenPeetersVanAssche2008]; unregistered): handles
`.forward x` via `simSpongeForward` and `.inverse y` by returning any recorded preimage or
sampling a fresh `(x_r, x_c) ← U_R × U_C`. -/
@[expose] noncomputable def simSpongeRP {M R C : Type}
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    IndiffSimulator M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C) where
  State := SpongeIndiffSimState R C
  init := ⟨[], fun c => if c = 0 then some (0, []) else none⟩
  sim q st :=
    match q with
    | .forward x => simSpongeForward k padInv x st
    | .inverse y =>
      match invLookup st.table y with
      | some x => pure (x, st)
      | none => do
        let xr ← ProbOracleComp.sample (ProbComp.uniform R)
        let xc ← ProbOracleComp.sample (ProbComp.uniform C)
        let x : R × C := (xr, xc)
        pure (x, ⟨(x, y) :: st.table, st.capTree⟩)

theorem indiffIdealGame_simSpongeRF_eq_simSpongeRP_liftRF {M R C : Type}
    [DecidableEq M] [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) D =
      indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
        (spongeLiftRF D) := by
  unfold indiffIdealGame spongeLiftRF
  congr 1; funext f₀
  rw [interpret_interpret]
  congr 1; congr 1; congr 1
  funext q
  rcases q with n | (m | x) <;> (dsimp only; rw [interpret_query]; rfl)

/-! ### Per-block lazy random-oracle cache completion -/

/-- Insert any missing coordinates `(m, j)` of `d` into per-block cache `c`. -/
@[expose] def spongeInsertMissing {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (c : List ((M × Fin (k + 1)) × R)) :
    List ((M × Fin (k + 1)) × R) :=
  (List.finRange (k + 1)).foldl
    (fun acc j => match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc) c

/-- Sample a full `(k + 1)`-block digest for `m` consistent with all coordinates already cached in
`c`, drawing every uncached coordinate independently and uniformly from `R`. -/
@[expose] noncomputable def spongeFillMsg {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) : PMF (Fin (k + 1) → R) :=
  Probability.PMF.pi fun j : Fin (k + 1) =>
    match c.lookup (m, j) with
    | some r => PMF.pure r
    | none => PMF.uniformOfFintype R

/-- Complete a per-block cache `c` into a full `RandomOracle.Cache` on all messages listed in
`ms`. -/
@[expose] noncomputable def spongeCompleteOn {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) :
    List M → PMF (RandomOracle.Cache (fun _ : M => Fin (k + 1) → R))
  | [] => PMF.pure fun _ => none
  | m :: ms =>
    if m ∈ ms then spongeCompleteOn c ms
    else (spongeCompleteOn c ms).bind fun cache =>
      (spongeFillMsg c m).map fun d => Function.update cache m (some d)

/-- Complete a per-block cache `c` on every message appearing in `c`. -/
@[expose] noncomputable def spongeCompleteCache {M R : Type} [DecidableEq M]
    [Fintype R] [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) :
    PMF (RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :=
  spongeCompleteOn c (c.map (Prod.fst ∘ Prod.fst))

theorem spongeFillMsg_congr {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    {c₁ c₂ : List ((M × Fin (k + 1)) × R)} {m : M}
    (h : ∀ j, c₁.lookup (m, j) = c₂.lookup (m, j)) :
    spongeFillMsg c₁ m = spongeFillMsg c₂ m := by
  unfold spongeFillMsg; congr 1; funext j; rw [h j]

theorem spongeFillMsg_eq_uniform {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    {c : List ((M × Fin (k + 1)) × R)} {m : M} (h : ∀ j, c.lookup (m, j) = none) :
    spongeFillMsg c m = PMF.uniformOfFintype (Fin (k + 1) → R) := by
  have heq : (fun j : Fin (k + 1) => match c.lookup (m, j) with
      | some r => PMF.pure r | none => PMF.uniformOfFintype R) =
      fun _ => PMF.uniformOfFintype R := funext fun j => by simp [h j]
  unfold spongeFillMsg; rw [heq]; exact Probability.PMF.pi_uniformOfFintype

theorem spongeFillMsg_eq_pure {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    {c : List ((M × Fin (k + 1)) × R)} {m : M} {d : Fin (k + 1) → R}
    (h : ∀ j, c.lookup (m, j) = some (d j)) :
    spongeFillMsg c m = PMF.pure d := by
  classical
  ext d'
  simp only [spongeFillMsg, Probability.PMF.pi_apply, h, PMF.pure_apply]
  by_cases heq : d' = d
  · subst heq; simp
  · simp only [heq, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, d' j ≠ d j := by simpa only [funext_iff, not_forall] using heq
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem spongeCompleteOn_congr {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    {c₁ c₂ : List ((M × Fin (k + 1)) × R)} {ms : List M}
    (h : ∀ m ∈ ms, ∀ j, c₁.lookup (m, j) = c₂.lookup (m, j)) :
    spongeCompleteOn c₁ ms = spongeCompleteOn c₂ ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold spongeCompleteOn
    split_ifs
    · exact ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    · rw [ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'),
        spongeFillMsg_congr (h m List.mem_cons_self)]

theorem spongeCompleteOn_support_none {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    (c : List ((M × Fin (k + 1)) × R)) (ms : List M)
    {cache : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)}
    (hcache : cache ∈ (spongeCompleteOn c ms).support) {m : M} (hm : m ∉ ms) :
    cache m = none := by
  induction ms generalizing cache with
  | nil =>
    simp only [spongeCompleteOn, PMF.mem_support_pure_iff] at hcache
    subst hcache; rfl
  | cons a ms ih =>
    have hma : m ≠ a := fun heq => by subst heq; exact hm List.mem_cons_self
    have hmms : m ∉ ms := fun h => hm (List.mem_cons_of_mem _ h)
    unfold spongeCompleteOn at hcache
    split_ifs at hcache
    · exact ih hcache hmms
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hcache
      obtain ⟨c0, hc0, d, _, rfl⟩ := hcache
      rw [Function.update_of_ne hma]; exact ih hc0 hmms

private theorem spongeCompleteOn_cons_mem_pull {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (ms : List M) (hm : m ∈ ms) :
    spongeCompleteOn c ms =
      (spongeCompleteOn c (ms.filter (· ≠ m))).bind fun cache =>
        (spongeFillMsg c m).map fun d => Function.update cache m (some d) := by
  induction ms with
  | nil => simp at hm
  | cons a ms ih =>
    by_cases ham : a = m
    · subst ham
      have hfilt_cons : (a :: ms).filter (fun x => decide (x ≠ a)) =
          ms.filter (fun x => decide (x ≠ a)) := by simp
      rw [hfilt_cons]
      conv_lhs => unfold spongeCompleteOn
      by_cases hmem : a ∈ ms
      · simp only [hmem, ↓reduceIte]; exact ih hmem
      · have hfilt : ms.filter (fun x => decide (x ≠ a)) = ms :=
          List.filter_eq_self.mpr fun x hx =>
            decide_eq_true fun heq => by subst heq; exact hmem hx
        rw [hfilt]; simp [hmem]
    · have hmms : m ∈ ms := (List.mem_cons.mp hm).resolve_left (Ne.symm ham)
      have hfilt_cons : (a :: ms).filter (fun x => decide (x ≠ m)) =
          a :: ms.filter (fun x => decide (x ≠ m)) := by simp [ham]
      rw [hfilt_cons]
      have ha_mem : a ∈ ms.filter (fun x => decide (x ≠ m)) ↔ a ∈ ms := by simp [ham]
      by_cases hams : a ∈ ms
      · conv_lhs => unfold spongeCompleteOn
        conv_rhs => arg 1; unfold spongeCompleteOn
        simp only [hams, ha_mem.mpr hams, ↓reduceIte]; exact ih hmms
      · have hanot : a ∉ ms.filter (fun x => decide (x ≠ m)) := mt ha_mem.mp hams
        conv_lhs => unfold spongeCompleteOn
        conv_rhs => arg 1; unfold spongeCompleteOn
        simp only [hams, hanot, ↓reduceIte, ih hmms, PMF.bind_bind, PMF.bind_map]
        congr 1; funext cache
        simp only [PMF.map, Function.comp_def]
        rw [PMF.bind_comm]
        congr 1; funext da
        congr 1; funext dm
        exact congrArg PMF.pure (Function.update_comm ham _ _ cache).symm

private theorem spongeFillMsg_bind_cons {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1))
    (hc : c.lookup (m, j) = none) :
    (PMF.uniformOfFintype R).bind (fun r =>
        (spongeFillMsg (((m, j), r) :: c) m).map fun d => (r, d)) =
      (spongeFillMsg c m).map fun d => (d j, d) := by
  have hfill (r : R) : spongeFillMsg (((m, j), r) :: c) m =
      Probability.PMF.pi (Function.update
        (fun i : Fin (k + 1) => match c.lookup (m, i) with
          | some v => PMF.pure v | none => PMF.uniformOfFintype R) j (PMF.pure r)) := by
    unfold spongeFillMsg; congr 1; funext i
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (m, i) ≠ (m, j) := fun h => hij (Prod.mk.inj h).2
      simp [Function.update_of_ne hij, List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
  simp_rw [hfill]
  have hp := Probability.PMF.pi_bind_update_pair
    (fun i : Fin (k + 1) => match c.lookup (m, i) with
      | some v => PMF.pure v | none => PMF.uniformOfFintype R) j
  simpa [spongeFillMsg, hc] using hp

/-- Stepping `spongeCompleteCache` on a fresh per-block miss `((m, j), r)` commutes with
`RandomOracle.answer` followed by projecting coordinate `j`. -/
theorem spongeCompleteCache_step_P_miss {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1))
    (hc : c.lookup (m, j) = none) :
    (PMF.uniformOfFintype R).bind (fun r =>
        (spongeCompleteCache (((m, j), r) :: c)).map fun cache => (r, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache).map
          fun (d, cache') => (d j, cache') := by
  have hpi := spongeFillMsg_bind_cons c m j hc
  have hpull (r : R) : spongeCompleteCache (((m, j), r) :: c) =
      (spongeCompleteOn c ((c.map (·.1.1)).filter (· ≠ m))).bind fun cache =>
        (spongeFillMsg (((m, j), r) :: c) m).map fun d => Function.update cache m (some d) := by
    unfold spongeCompleteCache; dsimp only [Function.comp_def]
    rw [List.map_cons, spongeCompleteOn_cons_mem_pull _ m _ List.mem_cons_self]
    have hfm : (m :: c.map (·.1.1)).filter (fun x => decide (x ≠ m)) =
        (c.map (·.1.1)).filter (fun x => decide (x ≠ m)) := by simp
    rw [hfm]; congr 1
    refine spongeCompleteOn_congr fun m' hm' i => ?_
    have hne : (m', i) ≠ (m, j) := fun h =>
      (by simpa using (List.mem_filter.mp hm').2 : m' ≠ m) (Prod.mk.inj h).1
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
  simp_rw [hpull, PMF.map_bind]; rw [PMF.bind_comm]
  by_cases hm : m ∈ c.map (·.1.1)
  · conv_rhs =>
      unfold spongeCompleteCache; dsimp only [Function.comp_def]
      rw [spongeCompleteOn_cons_mem_pull c m _ hm]
    rw [PMF.bind_bind]; congr 1; funext cache
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    have hupd : (fun d : Fin (k + 1) → R =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m
          (Function.update cache m (some d))).map fun (d', c') => (d' j, c')) =
        fun d => PMF.pure (d j, Function.update cache m (some d)) := funext fun d => by
      rw [RandomOracle.answer_of_some _ _ m d (Function.update_self m (some d) cache), PMF.pure_map]
    rw [hupd]
    simpa [PMF.map_bind, PMF.map_comp, PMF.map, Function.comp_def] using
      congrArg (PMF.map fun p : R × (Fin (k + 1) → R) =>
        (p.1, Function.update cache m (some p.2))) hpi
  · have hfilt : (c.map (·.1.1)).filter (· ≠ m) = c.map (·.1.1) :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true fun heq => by subst heq; exact hm hx
    have hnone_all : ∀ i, c.lookup (m, i) = none := fun i => by
      cases hl : c.lookup (m, i) with
      | none => rfl
      | some v =>
        obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp hl
        exact absurd (List.mem_map.mpr ⟨((m, i), v),
          heq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩) hm
    rw [hfilt]; unfold spongeCompleteCache; dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun cache hcache => ?_
    rw [RandomOracle.answer_of_none _ _ m (spongeCompleteOn_support_none c _ hcache hm),
      PMF.map_comp]
    have hstep := congrArg (PMF.map fun p : R × (Fin (k + 1) → R) =>
        (p.1, Function.update cache m (some p.2))) hpi
    rw [spongeFillMsg_eq_uniform hnone_all] at hstep
    simpa [PMF.map_bind, PMF.map_comp, Function.comp_def] using hstep

/-- Stepping `spongeCompleteCache` on a per-block cache hit `c.lookup (m, j) = some r` commutes
with `RandomOracle.answer` followed by projecting coordinate `j`. -/
theorem spongeCompleteCache_step_P_hit {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1)) (r : R)
    (hc : c.lookup (m, j) = some r) :
    (spongeCompleteCache c).map (fun cache => (r, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache).map
          fun (d, cache') => (d j, cache') := by
  obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp hc
  have hm : m ∈ c.map (·.1.1) :=
    List.mem_map.mpr ⟨((m, j), r), heq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩
  unfold spongeCompleteCache; dsimp only [Function.comp_def]
  rw [spongeCompleteOn_cons_mem_pull c m _ hm, PMF.map_bind, PMF.bind_bind]
  congr 1; funext cache
  rw [PMF.bind_map, PMF.map_comp]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  have hdj : d j = r := by
    have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
    simp only [hc, PMF.mem_support_pure_iff] at h; exact h
  dsimp only [Function.comp_def]
  have hupd : (Function.update cache m (some d) :
      RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) m = some d :=
    Function.update_self m (some d) cache
  rw [RandomOracle.answer_of_some _ _ m d hupd, PMF.pure_map]
  simp [hdj]

private theorem spongeInsertMissing_step_props {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (acc : List ((M × Fin (k + 1)) × R)) (j₀ : Fin (k + 1))
    (hacc : ∀ j r, acc.lookup (m, j) = some r → d j = r) :
    let nxt := match acc.lookup (m, j₀) with | some _ => acc | none => ((m, j₀), d j₀) :: acc
    (∀ j r, nxt.lookup (m, j) = some r → d j = r) ∧
      nxt.lookup (m, j₀) = some (d j₀) ∧
      (∀ j r, acc.lookup (m, j) = some r → nxt.lookup (m, j) = some r) ∧
      (∀ m' j, m' ≠ m → nxt.lookup (m', j) = acc.lookup (m', j)) ∧
      (∀ e ∈ acc, e ∈ nxt) := by
  intro nxt; dsimp only [nxt]
  cases hlu : acc.lookup (m, j₀) with
  | some v => exact ⟨hacc, hacc j₀ v hlu ▸ hlu, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h⟩
  | none =>
    refine ⟨fun j r hl => ?_, by simp, fun j r hl => ?_, fun m' j hne => ?_,
      fun _ he => List.mem_cons_of_mem _ he⟩
    · by_cases hjj : j = j₀
      · subst hjj; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; exact hl
      · have hne : (m, j) ≠ (m, j₀) := fun h => hjj (Prod.mk.inj h).2
        simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] at hl; exact hacc j r hl
    · have hne : (m, j) ≠ (m, j₀) := fun h => by rw [h, hlu] at hl; cases hl
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hl]
    · have hne' : (m', j) ≠ (m, j₀) := fun h => hne (Prod.mk.inj h).1
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne']

theorem spongeInsertMissing_lookup {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (c : List ((M × Fin (k + 1)) × R))
    (hagree : ∀ j r, c.lookup (m, j) = some r → d j = r) :
    (∀ j, (spongeInsertMissing m d c).lookup (m, j) = some (d j)) ∧
      (∀ m' j, m' ≠ m → (spongeInsertMissing m d c).lookup (m', j) = c.lookup (m', j)) ∧
      (∀ e ∈ c, e ∈ spongeInsertMissing m d c) ∧
      m ∈ (spongeInsertMissing m d c).map (Prod.fst ∘ Prod.fst) := by
  let step := fun (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) =>
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      (∀ j r, acc.lookup (m, j) = some r → d j = r) →
      (∀ j ∈ js, (js.foldl step acc).lookup (m, j) = some (d j)) ∧
      (∀ j r, acc.lookup (m, j) = some r → (js.foldl step acc).lookup (m, j) = some r) ∧
      (∀ m' j, m' ≠ m → (js.foldl step acc).lookup (m', j) = acc.lookup (m', j)) ∧
      (∀ e ∈ acc, e ∈ js.foldl step acc) := by
    intro js; induction js with
    | nil => intro acc _; exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h => h,
        fun _ _ _ => rfl, fun _ h => h⟩
    | cons j₀ js ih =>
      intro acc hacc
      obtain ⟨ha, hj₀, ho, hot, hsub⟩ := spongeInsertMissing_step_props m d acc j₀ hacc
      obtain ⟨h1, h2, h3, h4⟩ := ih (step acc j₀) ha
      refine ⟨fun j hj => ?_, fun j r hl => h2 j r (ho j r hl),
        fun m' j hne => (h3 m' j hne).trans (hot m' j hne), fun e he => h4 e (hsub e he)⟩
      rcases List.mem_cons.mp hj with hj0 | hrest
      · rw [hj0]; exact h2 j₀ (d j₀) hj₀
      · exact h1 j hrest
  obtain ⟨h1, _, h3, h4⟩ := hfold (List.finRange (k + 1)) c hagree
  have hall : ∀ j, (spongeInsertMissing m d c).lookup (m, j) = some (d j) :=
    fun j => h1 j (List.mem_finRange j)
  refine ⟨hall, h3, h4, ?_⟩
  obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp (hall ⟨0, Nat.zero_lt_succ k⟩)
  exact List.mem_map.mpr ⟨((m, ⟨0, Nat.zero_lt_succ k⟩), d ⟨0, Nat.zero_lt_succ k⟩),
    heq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩

/-- Stepping `spongeCompleteCache` on an `H(m)` query via `spongeFillMsg` + `spongeInsertMissing`
commutes with `RandomOracle.answer` on `m`. -/
theorem spongeCompleteCache_step_H {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) :
    (spongeFillMsg c m).bind (fun d =>
        (spongeCompleteCache (spongeInsertMissing m d c)).map fun cache => (d, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache := by
  have hstep_d : ∀ d ∈ (spongeFillMsg c m).support,
      spongeCompleteCache (spongeInsertMissing m d c) =
        (spongeCompleteOn c ((c.map (·.1.1)).filter (· ≠ m))).map
          fun cache => Function.update cache m (some d) := by
    intro d hd
    have hagree : ∀ j r, c.lookup (m, j) = some r → d j = r := fun j r hl => by
      have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
      simp only [hl, PMF.mem_support_pure_iff] at h; exact h
    obtain ⟨hall, hother, hsub, hmem⟩ := spongeInsertMissing_lookup m d c hagree
    dsimp only [Function.comp_def] at hmem
    unfold spongeCompleteCache; dsimp only [Function.comp_def]
    rw [spongeCompleteOn_cons_mem_pull _ m _ hmem, spongeFillMsg_eq_pure hall]
    have hfilt_eq :
        ((spongeInsertMissing m d c).map (·.1.1)).filter (· ≠ m) =
          (c.map (·.1.1)).filter (· ≠ m) := by
      have hfold_map : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
          ((js.foldl (fun a j => match a.lookup (m, j) with
              | some _ => a | none => ((m, j), d j) :: a) acc).map (·.1.1)).filter (· ≠ m) =
            (acc.map (·.1.1)).filter (· ≠ m) := by
        intro js; induction js with
        | nil => intro _; rfl
        | cons j₀ js ih =>
          intro acc; rw [List.foldl_cons, ih]
          cases acc.lookup (m, j₀) <;> simp
      exact hfold_map (List.finRange (k + 1)) c
    rw [hfilt_eq, spongeCompleteOn_congr (c₂ := c) fun m' hm' j =>
      hother m' j (by simpa using (List.mem_filter.mp hm').2)]
    simp [PMF.map, PMF.pure_bind, Function.comp_def]
  rw [Probability.PMF.bind_congr_on_support _ _ _ fun d hd => by rw [hstep_d d hd, PMF.map_comp]]
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  by_cases hm : m ∈ c.map (·.1.1)
  · conv_rhs =>
      unfold spongeCompleteCache; dsimp only [Function.comp_def]
      rw [spongeCompleteOn_cons_mem_pull c m _ hm]
    rw [PMF.bind_bind]
    congr 1; funext cache
    simp only [PMF.bind_map, Function.comp_def]
    congr 1; funext d
    have hupd : (Function.update cache m (some d) :
        RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) m = some d :=
      Function.update_self m (some d) cache
    rw [RandomOracle.answer_of_some _ _ m d hupd]
  · have hfilt : (c.map (·.1.1)).filter (· ≠ m) = c.map (·.1.1) :=
      List.filter_eq_self.mpr fun x hx =>
        decide_eq_true fun heq => by subst heq; exact hm hx
    have hnone_all : ∀ i, c.lookup (m, i) = none := fun i => by
      cases hl : c.lookup (m, i) with
      | none => rfl
      | some v =>
        obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp hl
        exact absurd (List.mem_map.mpr ⟨((m, i), v),
          heq ▸ List.mem_append_right _ List.mem_cons_self, rfl⟩) hm
    rw [hfilt]; unfold spongeCompleteCache; dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun cache hcache => ?_
    rw [RandomOracle.answer_of_none _ _ m (spongeCompleteOn_support_none c _ hcache hm),
      spongeFillMsg_eq_uniform hnone_all]; rfl

/-! ### Association-list helpers, partial sponge walks, and touched capacities -/

/-- Follow a sequence of absorbed blocks along recorded primitive table `T` from state `st`. -/
@[expose] def spongeWalk {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) : R × C → List R → Option (R × C)
  | st, [] => some st
  | st, b :: bs => (T.lookup (st.1 + b, st.2)).bind fun st' => spongeWalk T st' bs

theorem spongeWalk_append {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (st : R × C) (a b : List R) :
    spongeWalk T st (a ++ b) = (spongeWalk T st a).bind fun st' => spongeWalk T st' b := by
  induction a generalizing st with
  | nil => simp [spongeWalk]
  | cons x xs ih =>
    simp only [List.cons_append, spongeWalk]
    cases T.lookup (st.1 + x, st.2) <;> simp [ih]

theorem spongeWalk_concat {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (st : R × C) (a : List R) (b : R) :
    spongeWalk T st (a ++ [b]) =
      (spongeWalk T st a).bind fun st' => T.lookup (st'.1 + b, st'.2) := by
  rw [spongeWalk_append]; cases spongeWalk T st a <;> simp [spongeWalk]

theorem spongeWalk_eq_some_absorb {R C : Type} [AddGroup R]
    [DecidableEq R] [DecidableEq C] {f : R × C → R × C} {T : List ((R × C) × (R × C))}
    (hf : ∀ p ∈ T, f p.1 = p.2) {st v : R × C} {bs : List R} (hw : spongeWalk T st bs = some v) :
    bs.foldl (absorbStep f) st = v := by
  induction bs generalizing st with
  | nil => simp only [spongeWalk, Option.some.injEq] at hw; exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw
    obtain ⟨st', hl, hrest⟩ := hw
    simp only [List.foldl_cons, absorbStep, hf _ (List.mem_of_lookup_eq_some hl)]
    exact ih hrest

theorem spongeWalk_mono_of_sub {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    {T₁ T₂ : List ((R × C) × (R × C))} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {st v : R × C} {bs : List R} (hw : spongeWalk T₁ st bs = some v) :
    spongeWalk T₂ st bs = some v := by
  induction bs generalizing st with
  | nil => exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨st', hl, hrest⟩ := hw
    exact ⟨st', (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
      (hsub _ (List.mem_of_lookup_eq_some hl)), ih hrest⟩

theorem spongeWalk_cons_preserve {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    {T : List ((R × C) × (R × C))} {x y : R × C} (hx : T.lookup x = none)
    {st v : R × C} {bs : List R} (hw : spongeWalk T st bs = some v) :
    spongeWalk ((x, y) :: T) st bs = some v := by
  induction bs generalizing st with
  | nil => exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨st', hl, hrest⟩ := hw
    have hne : (st.1 + b, st.2) ≠ x := fun heq => by subst heq; simp [hx] at hl
    exact ⟨st', by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]; exact hl, ih hrest⟩

/-- Capacities already touched by `0` or by any domain/range entry of `T`. -/
@[expose] def spongeTouchedCap {R C : Type} [Zero C]
    (T : List ((R × C) × (R × C))) (c : C) : Prop :=
  c = 0 ∨ ∃ p ∈ T, let ((_, c₁), (_, c₂)) := p; c₁ = c ∨ c₂ = c

/-- Decidable boolean test for `spongeTouchedCap`. -/
@[expose] def spongeTouchedCapBool {R C : Type} [Zero C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (c : C) : Bool :=
  decide (c = 0) || T.any fun ((_, c₁), (_, c₂)) => decide (c₁ = c ∨ c₂ = c)

theorem spongeTouchedCapBool_eq_true_iff {R C : Type} [Zero C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (c : C) :
    spongeTouchedCapBool T c = true ↔ spongeTouchedCap T c := by
  simp [spongeTouchedCapBool, spongeTouchedCap]

theorem spongeCard_filter_touchedCap_le {R C : Type} [Zero C] [Fintype C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) :
    (Finset.univ.filter fun c : C => spongeTouchedCapBool T c = true).card ≤ 2 * T.length + 1 := by
  have hsub : (Finset.univ.filter fun c : C => spongeTouchedCapBool T c = true) ⊆
      ({(0 : C)} ∪ (T.map fun p => p.1.2).toFinset) ∪ (T.map fun p => p.2.2).toFinset := by
    intro c hc
    rw [Finset.mem_filter, spongeTouchedCapBool_eq_true_iff] at hc
    rcases hc.2 with rfl | ⟨p, hp, hcc⟩
    · simp
    · rcases (by simpa using hcc : p.1.2 = c ∨ p.2.2 = c) with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (List.mem_toFinset.mpr (List.mem_map_of_mem hp)))
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ({(0 : C)} ∪ (T.map fun p => p.1.2).toFinset) (T.map fun p => p.2.2).toFinset
  have h3 := Finset.card_union_le {(0 : C)} (T.map fun p => p.1.2).toFinset
  have h4 : (T.map fun p => p.1.2).toFinset.card ≤ T.length :=
    (List.toFinset_card_le _).trans (by simp)
  have h5 : (T.map fun p => p.2.2).toFinset.card ≤ T.length :=
    (List.toFinset_card_le _).trans (by simp)
  simp only [Finset.card_singleton] at h3; omega

end Cslib.Crypto
