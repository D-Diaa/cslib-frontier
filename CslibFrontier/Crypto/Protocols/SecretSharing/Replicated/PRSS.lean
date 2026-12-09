/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Protocols.SecretSharing.Replicated

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Certified Word-Level Non-Interactive PRSS and PRZS

This module formalizes computational non-interactive Pseudorandom Secret Sharing (PRSS) and
Pseudorandom Zero-Sharing (PRZS) (motivated by [CramerDamgardIshai2005]) over `n`-bit XOR shares
and uniform `Cslib.Crypto.PseudorandomFunction` families, building on the maximal-unqualified
combinatorics in `CslibFrontier.Crypto.Protocols.SecretSharing.Replicated` and the certified
multi-key PRF hybrid theorem `Cslib.Crypto.PseudorandomFunction.multiKey_constantCount`.

## Scope

Every computational reduction (`prssWordToMultiKey` and `przsWordToMultiKey`) is certified
oracle-PPT (`IsOraclePPT`) via stateless open oracle substitution
(`IsOraclePPT.isOraclePPTOn_simulate`), yielding both quantitative `|(hiddenShares A B)|`-hop PRF
bounds (tightening to `1` hop for maximally corrupted `(n, t)` threshold coalitions `|B| = t`) and
full asymptotic `Game.Indistinguishable` theorems against all oracle-PPT distinguishers. Because
the party set `Party` and access structure `A` are fixed parameters of the game, the number of keys
is constant in the security parameter `n`, matching the constant-key-count hypothesis of
`PseudorandomFunction.multiKey_constantCount`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.xorWord`,
  `Cslib.Crypto.Protocols.SecretSharing.xorWords`: bitwise XOR on bit-string words and lists.
* `Cslib.Crypto.Protocols.SecretSharing.visibleSet`,
  `Cslib.Crypto.Protocols.SecretSharing.hiddenSet`,
  `Cslib.Crypto.Protocols.SecretSharing.visibleKeysWord`: key-partition indexing and packing of a
  coalition's corrupted PRF keys via `Cslib.BitString.blocksEquiv`.
* `Cslib.Crypto.Protocols.SecretSharing.prssWordShare`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordSecret`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordRealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordIdealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordToMultiKey`: word-level PRSS shares, real/ideal
  security games, and certified multi-key PRF reduction.
* `Cslib.Crypto.Protocols.SecretSharing.PRZSWordAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.przsThresholdBoolWeights`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordShare`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordRealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordIdealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordToMultiKey`: word-level PRZS shares over even-weight
  Boolean masks, real/ideal security games, and certified multi-key PRF reduction.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.prssWord_reconstruct`: exact non-interactive XOR
  reconstruction of `prssWordSecret` by every authorized coalition.
* `Cslib.Crypto.Protocols.SecretSharing.isOraclePPT_prssWordToMultiKey`: `prssWordToMultiKey` is
  oracle-PPT.
* `Cslib.Crypto.Protocols.SecretSharing.prssWord_advantage_le`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWord_threshold_advantage_le_single`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWord_indistinguishable`: quantitative, single-hop
  threshold, and asymptotic `Game.Indistinguishable` PRSS security from `PseudorandomFunction`.
* `Cslib.Crypto.Protocols.SecretSharing.przsWord_xor_sum_eq_zero`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordIdeal_xor_sum_eq_zero`: exact per-query zero-XOR
  identities in both real and ideal PRZS worlds.
* `Cslib.Crypto.Protocols.SecretSharing.isOraclePPT_przsWordToMultiKey`: `przsWordToMultiKey` is
  oracle-PPT.
* `Cslib.Crypto.Protocols.SecretSharing.przsWord_advantage_le`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWord_threshold_advantage_le_single`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWord_indistinguishable`: quantitative, single-hop
  threshold, and asymptotic `Game.Indistinguishable` PRZS security from `PseudorandomFunction`.

## References

* [R. Cramer, I. Damgård, and Y. Ishai, *Share Conversion, Pseudorandom Secret-Sharing and
  Applications to Secure Computation*][CramerDamgardIshai2005].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal

/-! ## Word-Level Bitwise XOR Algebra -/

section XorWords

/-- Bitwise XOR of two bit-string words. -/
@[expose] def xorWord (a b : List Bool) : List Bool :=
  List.zipWith Bool.xor a b

/-- Right fold of `xorWord` over a list of `n`-bit words, starting from `List.replicate n false`. -/
@[expose] def xorWords (n : ℕ) (ws : List (List Bool)) : List Bool :=
  ws.foldr xorWord (List.replicate n false)

@[simp] private theorem xorWords_nil (n : ℕ) : xorWords n [] = List.replicate n false := rfl

@[simp] private theorem xorWords_cons (n : ℕ) (w : List Bool) (ws : List (List Bool)) :
    xorWords n (w :: ws) = xorWord w (xorWords n ws) := rfl

theorem length_xorWord {n : ℕ} {a b : List Bool} (ha : a.length = n) (hb : b.length = n) :
    (xorWord a b).length = n := by
  simp [xorWord, ha, hb]

theorem xorWord_comm (a b : List Bool) : xorWord a b = xorWord b a := by
  apply List.ext_getElem
  · simp [xorWord, Nat.min_comm]
  · intro i h1 h2
    simp only [xorWord, List.getElem_zipWith]
    exact Bool.xor_comm _ _

theorem xorWord_assoc (a b c : List Bool) :
    xorWord (xorWord a b) c = xorWord a (xorWord b c) := by
  apply List.ext_getElem
  · simp [xorWord, Nat.min_assoc]
  · intro i h1 h2
    simp [xorWord]

theorem xorWord_replicate_false_left {n : ℕ} {a : List Bool} (ha : a.length = n) :
    xorWord (List.replicate n false) a = a := by
  apply List.ext_getElem
  · simp [xorWord, ha]
  · intro i h1 h2
    simp [xorWord]

theorem xorWord_replicate_false_right {n : ℕ} {a : List Bool} (ha : a.length = n) :
    xorWord a (List.replicate n false) = a := by
  rw [xorWord_comm, xorWord_replicate_false_left ha]

theorem xorWord_self {n : ℕ} {a : List Bool} (ha : a.length = n) :
    xorWord a a = List.replicate n false := by
  apply List.ext_getElem
  · simp [xorWord, ha]
  · intro i h1 h2
    simp [xorWord]

theorem length_xorWords {n : ℕ} {ws : List (List Bool)} (hws : ∀ w ∈ ws, w.length = n) :
    (xorWords n ws).length = n := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    exact length_xorWord (hws w List.mem_cons_self)
      (ih fun u hu => hws u (List.mem_cons_of_mem w hu))

private theorem xorWords_append {n : ℕ} {xs ys : List (List Bool)}
    (hys : ∀ w ∈ ys, w.length = n) :
    xorWords n (xs ++ ys) = xorWord (xorWords n xs) (xorWords n ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, xorWords_nil]
    exact (xorWord_replicate_false_left (length_xorWords hys)).symm
  | cons x xs ih =>
    simp only [List.cons_append, xorWords_cons] at ih ⊢
    rw [ih, xorWord_assoc]

private theorem xorWords_perm {n : ℕ} {xs ys : List (List Bool)} (hperm : xs.Perm ys) :
    xorWords n xs = xorWords n ys := by
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    simp only [xorWords_cons] at ih ⊢
    rw [ih]
  | swap x y l =>
    simp only [xorWords_cons]
    rw [← xorWord_assoc, xorWord_comm y x, xorWord_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem xorWords_map_xorWord {α : Type*} (n : ℕ) (xs : List α)
    (f g : α → List Bool) :
    xorWords n (xs.map fun a => xorWord (f a) (g a)) =
      xorWord (xorWords n (xs.map f)) (xorWords n (xs.map g)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, xorWords_nil]
    exact (xorWord_replicate_false_left List.length_replicate).symm
  | cons a xs ih =>
    simp only [List.map_cons, xorWords_cons] at ih ⊢
    rw [ih, xorWord_assoc, ← xorWord_assoc (g a), xorWord_comm (g a), xorWord_assoc,
      ← xorWord_assoc]

private theorem xorWords_replicate_false (n k : ℕ) :
    xorWords n (List.replicate k (List.replicate n false)) = List.replicate n false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, xorWords_cons] at ih ⊢
    rw [ih, xorWord_replicate_false_left List.length_replicate]

private theorem xorWords_map_comm {α β : Type*} (n : ℕ) (xs : List α) (ys : List β)
    (f : α → β → List Bool) :
    xorWords n (xs.map fun a => xorWords n (ys.map fun b => f a b)) =
      xorWords n (ys.map fun b => xorWords n (xs.map fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, xorWords_nil]
    have hconst : (ys.map fun _ => List.replicate n false) =
        List.replicate ys.length (List.replicate n false) := by
      simp [List.map_const']
    rw [hconst, xorWords_replicate_false]
  | cons a xs ih =>
    simp only [List.map_cons, xorWords_cons] at ih ⊢
    rw [ih, ← xorWords_map_xorWord]

private theorem xorWords_map_ite_even {α : Type*} [Fintype α]
    (n : ℕ) (p : α → Bool) (w : List Bool) (hw : w.length = n)
    (heven : ((Finset.univ : Finset α).filter fun a => p a = true).card % 2 = 0) :
    xorWords n ((List.ofFn (Fintype.equivFin α).symm).map fun a =>
        if p a then w else List.replicate n false) =
      List.replicate n false := by
  have haux : ∀ (l : List α),
      xorWords n (l.map fun a => if p a then w else List.replicate n false) =
        if l.countP p % 2 = 0 then List.replicate n false else w := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, xorWords_cons, List.countP_cons] at ih ⊢
      rw [ih]
      cases hpa : p a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        split_ifs
        · exact xorWord_replicate_false_left List.length_replicate
        · exact xorWord_replicate_false_left hw
      | true =>
        simp only [↓reduceIte]
        by_cases hmod : l.countP p % 2 = 0
        · have hmod1 : (l.countP p + 1) % 2 ≠ 0 := by omega
          simp only [hmod, hmod1, ↓reduceIte]
          exact xorWord_replicate_false_right hw
        · have hmod0 : (l.countP p + 1) % 2 = 0 := by omega
          simp only [hmod, hmod0, ↓reduceIte]
          exact xorWord_self hw
  rw [haux]
  have hcount : (List.ofFn (Fintype.equivFin α).symm).countP p =
      ((Finset.univ : Finset α).filter fun a => p a = true).card := by
    rw [List.countP_ofFn]
    refine Finset.card_bij (fun i _ => (Fintype.equivFin α).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact (Fintype.equivFin α).symm.injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨Fintype.equivFin α a, ?_, by simp⟩
      simp [ha]
  rw [hcount, ite_eq_left heven]

private theorem xorWords_filter_eq_map_ite {α : Type*} (n : ℕ) (l : List α)
    (p : α → Bool) (f : α → List Bool) (hf : ∀ a, (f a).length = n) :
    xorWords n ((l.filter p).map f) =
      xorWords n (l.map fun a => if p a then f a else List.replicate n false) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, xorWords_cons] at ih ⊢
    cases hpa : p a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih, xorWord_replicate_false_left (length_xorWords fun u hu => by
        rcases List.mem_map.mp hu with ⟨b, _, rfl⟩
        by_cases hpb : p b = true
        · simp [hpb, hf b]
        · simp [hpb])]
    | true =>
      simp only [↓reduceIte, List.map_cons, xorWords_cons]
      rw [ih]

private theorem xorWords_of_forall_even {α β : Type*} [Fintype α] (n : ℕ) (bs : List β)
    (p : β → α → Bool) (val : β → List Bool)
    (hlen : ∀ b, (val b).length = n)
    (heven : ∀ b, ((Finset.univ : Finset α).filter fun a => p b a = true).card % 2 = 0) :
    xorWords n (bs.map fun b =>
        xorWords n ((List.ofFn (Fintype.equivFin α).symm).map fun a =>
          if p b a then val b else List.replicate n false)) =
      List.replicate n false := by
  have hconst : (bs.map fun b =>
      xorWords n ((List.ofFn (Fintype.equivFin α).symm).map fun a =>
        if p b a then val b else List.replicate n false)) =
      List.replicate bs.length (List.replicate n false) := by
    simp_rw [fun b => xorWords_map_ite_even n (p b) (val b) (hlen b) (heven b)]
    exact List.map_const'
  rw [hconst, xorWords_replicate_false]

end XorWords

/-! ## Constant-List Operational Helpers and Efficiency -/

section OperationalHelpers

/-- XOR `prfOracle family n (keyBlock n idx keysVis) query` (truncated to `n` bits) over a constant
list `idxs` of visible-key block indices. -/
@[expose] def xorVisiblePrf (family : List Bool → List Bool → List Bool) (n : ℕ)
    (keysVis query : List Bool) : List ℕ → List Bool
  | [] => List.replicate n false
  | idx :: idxs =>
      xorWord ((prfOracle family n (keyBlock n idx keysVis) query).take n)
        (xorVisiblePrf family n keysVis query idxs)

/-- Query a constant list `chans` of hidden PRF channels on `query` (truncating each reply to `n`
bits) and XOR the replies. -/
@[expose] def xorQueryChannels {t : ℕ} (n : ℕ) (query : List Bool) :
    List (Fin t) → WordOracleComp (Fin t) (List Bool)
  | [] => pure (List.replicate n false)
  | j :: js => do
      let reply ← List.take n <$> ProbOracleComp.query (j, query)
      let rest ← xorQueryChannels n query js
      pure (xorWord reply rest)

private theorem xorVisiblePrf_eq_xorWords (family : List Bool → List Bool → List Bool) (n : ℕ)
    (keysVis query : List Bool) (idxs : List ℕ) :
    xorVisiblePrf family n keysVis query idxs =
      xorWords n (idxs.map fun idx =>
        (prfOracle family n (keyBlock n idx keysVis) query).take n) := by
  induction idxs with
  | nil => rfl
  | cons idx idxs ih =>
    simp only [xorVisiblePrf, List.map_cons, xorWords_cons] at ih ⊢
    rw [ih]

private theorem interpret_xorQueryChannels {t : ℕ} (O : Fin t × List Bool → List Bool)
    (n : ℕ) (query : List Bool) (chans : List (Fin t)) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun req => PMF.pure (O req))
        (xorQueryChannels n query chans) =
      PMF.pure (xorWords n (chans.map fun j => (O (j, query)).take n)) := by
  induction chans with
  | nil => rfl
  | cons j js ih =>
    simp only [xorQueryChannels, OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, PMF.monad_map_eq_map, PMF.monad_bind_eq_bind,
      PMF.pure_map, PMF.pure_bind, ih, OracleComp.interpret_pure, List.map_cons, xorWords_cons]
    rfl

private theorem computableInPolyTime_xorWord {α : Type} {enc : α ↪ List Bool}
    {f g : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun a => xorWord (f a) (g a)) enc encBits := by
  realize_ppt [xorWord]

private theorem computableInPolyTime_xorVisiblePrf
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (idxs : List ℕ) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List Bool => xorVisiblePrf family x.1.1 x.1.2 x.2 idxs)
      (encProd (encProd encUnary encBits) encBits) encBits := by
  induction idxs with
  | nil => realize_ppt [xorVisiblePrf]
  | cons idx idxs ih =>
    have hstep : ComputableInPolyTime
        (fun x : (ℕ × List Bool) × List Bool =>
          (prfOracle family x.1.1 (keyBlock x.1.1 idx x.1.2) x.2).take x.1.1)
        (encProd (encProd encUnary encBits) encBits) encBits := by
      realize_ppt [prfOracle, keyBlock]
    exact computableInPolyTime_xorWord hstep ih

private theorem isOraclePPTOn_xorQueryChannels {t : ℕ} {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {query : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hquery : ComputableInPolyTime query enc encBits)
    (chans : List (Fin t)) :
    IsOraclePPTOn enc encBits (fun a => xorQueryChannels (n a) (query a) chans) := by
  induction chans with
  | nil => realize_ppt [xorQueryChannels]
  | cons j js ih =>
    have hq : IsOraclePPTOn enc encBits
        (fun a => List.take (n a) <$>
          ProbOracleComp.query (spec := fun _ : Fin t × List Bool => List Bool) (j, query a)) := by
      realize_ppt
    have ih' : IsOraclePPTOn (encProd enc encBits) encBits
        (fun p => xorQueryChannels (n p.1) (query p.1) js) :=
      ih.preprocess (ComputableInPolyTime.fst enc encBits)
    have hfin : IsOraclePPTOn (Operation := Fin t) (encProd (encProd enc encBits) encBits) encBits
        (fun p : (α × List Bool) × List Bool => pure (xorWord p.1.2 p.2)) := by
      realize_ppt [xorWord]
    exact hq.bind_with (ih'.bind_with hfin)

private theorem isOraclePPTOn_xorBranch {Op : Type} {t : ℕ}
    {opEnc : Op ↪ List Bool} {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (idxs : List ℕ) (chans : List (Fin t)) :
    IsOraclePPTOn (encStatelessHandlerCall (encProd (encProd encUnary encBits) encBits) opEnc)
      encBits
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) =>
        if pair.2.2.length = pair.1.1.1 then do
          let hidXor ← xorQueryChannels pair.1.1.1 pair.2.2 chans
          pure (xorWord (xorVisiblePrf family pair.1.1.1 pair.1.2 pair.2.2 idxs) hidXor)
        else pure []) := by
  let encCaller := encProd (encProd encUnary encBits) encBits
  let encCall := encStatelessHandlerCall encCaller opEnc
  have hn : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) => pair.1.1.1)
      encCall encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst (encProd encUnary encBits) encBits).comp
        (ComputableInPolyTime.fst encCaller (encProd opEnc encBits)))
  have hkeys : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) => pair.1.2)
      encCall encBits :=
    (ComputableInPolyTime.snd (encProd encUnary encBits) encBits).comp
      (ComputableInPolyTime.fst encCaller (encProd opEnc encBits))
  have hq : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) => pair.2.2)
      encCall encBits :=
    (ComputableInPolyTime.snd opEnc encBits).comp
      (ComputableInPolyTime.snd encCaller (encProd opEnc encBits))
  have hvis : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) =>
        xorVisiblePrf family pair.1.1.1 pair.1.2 pair.2.2 idxs)
      encCall encBits :=
    (computableInPolyTime_xorVisiblePrf hfamily idxs).comp ((hn.prod hkeys).prod hq)
  have hhid : IsOraclePPTOn encCall encBits
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) =>
        xorQueryChannels pair.1.1.1 pair.2.2 chans) :=
    isOraclePPTOn_xorQueryChannels hn hq chans
  have hcond : ComputableInPolyTime
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) =>
        decide (pair.2.2.length = pair.1.1.1))
      encCall encBool := by
    have : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.1.length = p.2))
        (encProd encBits encUnary) encBool := by
      realize_ppt
    exact this.comp (hq.prod hn)
  have hpost : IsOraclePPTOn (Operation := Fin t) (encProd encCall encBits) encBits
      (fun p : (((ℕ × List Bool) × List Bool) × (Op × List Bool)) × List Bool =>
        pure (xorWord (xorVisiblePrf family p.1.1.1.1 p.1.1.2 p.1.2.2 idxs) p.2)) :=
    ComputableInPolyTime.isOraclePPTOn
      (computableInPolyTime_xorWord
        (hvis.comp (ComputableInPolyTime.fst encCall encBits))
        (ComputableInPolyTime.snd encCall encBits))
  simpa only [decide_eq_true_eq] using
    IsOraclePPTOn.cond hcond
      (hhid.bind_with
        (second := fun pair hidXor =>
          pure (xorWord (xorVisiblePrf family pair.1.1.1 pair.1.2 pair.2.2 idxs) hidXor))
        hpost)
      (ComputableInPolyTime.isOraclePPTOn (ComputableInPolyTime.const []))

private theorem isOraclePPT_sampleSimulate {Op : Type} [DecidableEq Op]
    {opEnc : Op ↪ List Bool} {tVis tHid : ℕ}
    {handler : ℕ → List Bool → Op × List Bool → WordOracleComp (Fin tHid) (List Bool)}
    (hhandler : IsOraclePPTOn
      (encStatelessHandlerCall (encProd (encProd encUnary encBits) encBits) opEnc) encBits
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) =>
        handler pair.1.1.1 pair.1.2 pair.2))
    {adversary : ℕ → List Bool → WordOracleComp Op Bool}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (fun n _ => do
      let keysVis ← ProbOracleComp.sample (BitString.sampleList (tVis * n))
      ProbOracleComp.simulate (handler n keysVis) (adversary n keysVis)) := by
  have hsim := hadversary.isOraclePPTOn_simulate
    (input := encProd (encProd encUnary encBits) encBits) (operationEncoding := opEnc)
    (handler := fun (caller : (ℕ × List Bool) × List Bool) (req : Op × List Bool) =>
      handler caller.1.1 caller.2 req)
    (prepare := fun caller : (ℕ × List Bool) × List Bool => (caller.1.1, caller.2))
    (by realize_ppt) hhandler
  have hsample : IsOraclePPTOn (Operation := Fin tHid) (encProd encUnary encBits) encBits
      (fun input : ℕ × List Bool =>
        ProbOracleComp.sample (BitString.sampleList (tVis * input.1))) := by
    realize_ppt
  exact (hsample.bind_with hsim).isOraclePPT

end OperationalHelpers

/-! ## Key-Partition Packing and Uniform Bit-String Equivalences -/

section KeyPacking

private theorem keyBlock_ofFn_blocksEquiv_symm {m n : ℕ} (ks : Fin m → BitString n) (i : Fin m) :
    keyBlock n i (List.ofFn (BitString.blocksEquiv.symm ks)) = List.ofFn (ks i) := by
  simpa only [keyBlock, BitString.listBlock, BitString.block_blocksEquiv_symm] using
    BitString.listBlock_ofFn (BitString.blocksEquiv.symm ks) i

private theorem take_prfOracle_keyBlock_blocksEquiv
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {m n : ℕ} (ks : Fin m → BitString n) (i : Fin m) {query : List Bool} (hq : query.length = n) :
    (prfOracle family n (keyBlock n i (List.ofFn (BitString.blocksEquiv.symm ks))) query).take n =
      prfOracle family n (List.ofFn (ks i)) query := by
  rw [keyBlock_ofFn_blocksEquiv_symm, prfOracle, ite_eq_left hq]
  exact List.take_of_length_le
    ((hlength _ _ (hq.trans List.length_ofFn.symm)).trans List.length_ofFn).le

private theorem uniformList_eq_map_blocksEquiv (m n : ℕ) :
    BitString.uniformList (m * n) =
      (PMF.uniformOfFintype (Fin m → BitString n)).map
        (fun ks => List.ofFn (BitString.blocksEquiv.symm ks)) := by
  rw [BitString.uniformList]
  relabel_uniform (BitString.blocksEquiv (α := Bool) (m := m) (k := n)) with w
  simp

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- The `k`-th maximal unqualified set visible to coalition `B`. -/
@[expose] noncomputable def visibleSet (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (k : Fin (visibleShares A B).card) : maxUnqual A :=
  let T := (visibleShares A B).equivFin.symm k
  ⟨T.val, ((mem_visibleShares A B T.val).mp T.property).1⟩

/-- The `j`-th maximal unqualified set hidden from coalition `B`. -/
@[expose] noncomputable def hiddenSet (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (j : Fin (hiddenShares A B).card) : maxUnqual A :=
  let T := (hiddenShares A B).equivFin.symm j
  ⟨T.val, ((mem_hiddenShares A B T.val).mp T.property).1⟩

/-- Pack coalition `B`'s corrupted PRF keys into a single `|(visibleShares A B)| * n`-bit word
using `Cslib.BitString.blocksEquiv`. -/
@[expose] noncomputable def visibleKeysWord (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (n : ℕ)
    (keys : maxUnqual A → BitString n) : List Bool :=
  List.ofFn (BitString.blocksEquiv.symm fun k : Fin (visibleShares A B).card =>
    keys (visibleSet A B k))

private noncomputable def combineWordKeys (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) {n : ℕ}
    (keysVis : Fin (visibleShares A B).card → BitString n)
    (keysHid : Fin (hiddenShares A B).card → BitString n) :
    maxUnqual A → BitString n :=
  fun T =>
    if h : B ⊆ T.val then
      keysHid
        ((hiddenShares A B).equivFin ⟨T.val, (mem_hiddenShares A B T.val).mpr ⟨T.property, h⟩⟩)
    else
      keysVis
        ((visibleShares A B).equivFin ⟨T.val, (mem_visibleShares A B T.val).mpr ⟨T.property, h⟩⟩)

private theorem combineWordKeys_visible (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) {n : ℕ} (keysVis : Fin (visibleShares A B).card → BitString n)
    (keysHid : Fin (hiddenShares A B).card → BitString n) (k : Fin (visibleShares A B).card) :
    combineWordKeys A B keysVis keysHid (visibleSet A B k) = keysVis k := by
  have hnot : ¬ B ⊆ ((visibleShares A B).equivFin.symm k).val :=
    ((mem_visibleShares A B _).mp ((visibleShares A B).equivFin.symm k).property).2
  dsimp only [combineWordKeys, visibleSet]
  rw [dite_eq_right hnot]
  exact congrArg keysVis (Equiv.apply_symm_apply (visibleShares A B).equivFin k)

private theorem combineWordKeys_hidden (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) {n : ℕ} (keysVis : Fin (visibleShares A B).card → BitString n)
    (keysHid : Fin (hiddenShares A B).card → BitString n) (j : Fin (hiddenShares A B).card) :
    combineWordKeys A B keysVis keysHid (hiddenSet A B j) = keysHid j := by
  have hsub : B ⊆ ((hiddenShares A B).equivFin.symm j).val :=
    ((mem_hiddenShares A B _).mp ((hiddenShares A B).equivFin.symm j).property).2
  dsimp only [combineWordKeys, hiddenSet]
  rw [dite_eq_left hsub]
  exact congrArg keysHid (Equiv.apply_symm_apply (hiddenShares A B).equivFin j)

private noncomputable def wordKeysSplitEquiv (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (n : ℕ) :
    ((Fin (hiddenShares A B).card → BitString n) × (Fin (visibleShares A B).card → BitString n)) ≃
      (maxUnqual A → BitString n) where
  toFun p := combineWordKeys A B p.2 p.1
  invFun keys := (fun j => keys (hiddenSet A B j), fun k => keys (visibleSet A B k))
  left_inv p := by
    rcases p with ⟨keysHid, keysVis⟩
    refine Prod.ext (funext fun j => combineWordKeys_hidden A B keysVis keysHid j)
      (funext fun k => combineWordKeys_visible A B keysVis keysHid k)
  right_inv keys := by
    funext T
    by_cases h : B ⊆ T.val
    · simp only [combineWordKeys, h, ↓reduceDIte, hiddenSet, Equiv.symm_apply_apply]
    · simp only [combineWordKeys, h, ↓reduceDIte, visibleSet, Equiv.symm_apply_apply]

private theorem uniformOfFintype_wordKeys_eq_bind (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (n : ℕ) {β : Type}
    (f : (maxUnqual A → BitString n) → PMF β) :
    (PMF.uniformOfFintype (maxUnqual A → BitString n)).bind f =
      (PMF.uniformOfFintype (Fin (hiddenShares A B).card → BitString n)).bind fun keysHid =>
        (PMF.uniformOfFintype (Fin (visibleShares A B).card → BitString n)).bind fun keysVis =>
          f (combineWordKeys A B keysVis keysHid) := by
  relabel_uniform (wordKeysSplitEquiv A B n).symm with keys
  simp only [wordKeysSplitEquiv, Equiv.coe_fn_symm_mk]
  congr 1
  exact ((wordKeysSplitEquiv A B n).right_inv keys).symm

private theorem eval_wordRealGame_eq_prfMultiRealGame {Op : Type}
    {family : List Bool → List Bool → List Bool} {n : ℕ}
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (realOracle : (maxUnqual A → BitString n) → Op × List Bool → List Bool)
    (simHandler : List Bool → Op × List Bool →
      WordOracleComp (Fin (hiddenShares A B).card) (List Bool))
    (adversary : ℕ → List Bool → WordOracleComp Op Bool)
    (hstep : ∀ (keysHid : Fin (hiddenShares A B).card → BitString n)
        (keysVis : Fin (visibleShares A B).card → BitString n) (req : Op × List Bool),
      PMF.pure (realOracle (combineWordKeys A B keysVis keysHid) req) =
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun q =>
            PMF.pure (prfOracle family n
              (keyBlock n q.1 (List.ofFn (BitString.blocksEquiv.symm keysHid))) q.2))
          (simHandler (List.ofFn (BitString.blocksEquiv.symm keysVis)) req)) :
    ProbComp.eval (do
        let keys ← ProbComp.uniform (maxUnqual A → BitString n)
        (adversary n (visibleKeysWord A B n keys)).run fun req => pure (realOracle keys req)) =
      ProbComp.eval (prfMultiRealGame family (hiddenShares A B).card (fun m _ => do
        let keysVis ← ProbOracleComp.sample (BitString.sampleList ((visibleShares A B).card * m))
        ProbOracleComp.simulate (simHandler keysVis) (adversary m keysVis)) n) := by
  simp only [prfMultiRealGame, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_simulate, ProbComp.eval_bind, ProbComp.eval_uniform,
    BitString.eval_sampleList, ProbOracleComp.eval_run, ProbComp.eval_pure]
  rw [uniformOfFintype_wordKeys_eq_bind A B n,
    uniformList_eq_map_blocksEquiv (hiddenShares A B).card n, PMF.bind_map]
  congr 1 with keysHid : 1
  dsimp only [Function.comp_apply]
  rw [uniformList_eq_map_blocksEquiv (visibleShares A B).card n, PMF.bind_map]
  congr 1 with keysVis : 1
  dsimp only [Function.comp_apply]
  have hvisEq : visibleKeysWord A B n (combineWordKeys A B keysVis keysHid) =
      List.ofFn (BitString.blocksEquiv.symm keysVis) := by
    simp only [visibleKeysWord, combineWordKeys_visible]
  rw [hvisEq]
  congr 2
  funext req
  exact hstep keysHid keysVis req

private theorem perm_ofFn_maxUnqual_append (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) :
    (List.ofFn (maxUnqual A).equivFin.symm).Perm
      (List.ofFn (visibleSet A B) ++ List.ofFn (hiddenSet A B)) := by
  have hinjV : Function.Injective (visibleSet A B) := fun k₁ k₂ h => by
    have hval : (visibleSet A B k₁).val = (visibleSet A B k₂).val := congrArg Subtype.val h
    exact (visibleShares A B).equivFin.symm.injective (Subtype.ext hval)
  have hinjH : Function.Injective (hiddenSet A B) := fun j₁ j₂ h => by
    have hval : (hiddenSet A B j₁).val = (hiddenSet A B j₂).val := congrArg Subtype.val h
    exact (hiddenShares A B).equivFin.symm.injective (Subtype.ext hval)
  have hdisj : ∀ T₁ ∈ List.ofFn (visibleSet A B), ∀ T₂ ∈ List.ofFn (hiddenSet A B), T₁ ≠ T₂ := by
    intro T₁ hV T₂ hH heq
    subst heq
    rcases List.mem_ofFn.mp hV with ⟨k, rfl⟩
    rcases List.mem_ofFn.mp hH with ⟨j, hj⟩
    have hnot : ¬ B ⊆ ((visibleShares A B).equivFin.symm k).val :=
      ((mem_visibleShares A B _).mp ((visibleShares A B).equivFin.symm k).property).2
    have hsub : B ⊆ ((hiddenShares A B).equivFin.symm j).val :=
      ((mem_hiddenShares A B _).mp ((hiddenShares A B).equivFin.symm j).property).2
    exact hnot (congrArg Subtype.val hj ▸ hsub)
  refine (List.perm_ext_iff_of_nodup
    (List.nodup_ofFn.mpr (maxUnqual A).equivFin.symm.injective)
    (List.nodup_append.mpr ⟨List.nodup_ofFn.mpr hinjV, List.nodup_ofFn.mpr hinjH, hdisj⟩)).mpr ?_
  intro T
  simp only [List.mem_ofFn, List.mem_append]
  constructor
  · intro _
    by_cases h : B ⊆ T.val
    · right
      refine ⟨(hiddenShares A B).equivFin
        ⟨T.val, (mem_hiddenShares A B T.val).mpr ⟨T.property, h⟩⟩, ?_⟩
      simp [hiddenSet]
    · left
      refine ⟨(visibleShares A B).equivFin
        ⟨T.val, (mem_visibleShares A B T.val).mpr ⟨T.property, h⟩⟩, ?_⟩
      simp [visibleSet]
  · intro _
    exact ⟨(maxUnqual A).equivFin T, by simp⟩

end KeyPacking

/-! ## Word-Level Non-Interactive PRSS -/

section WordPRSS

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- Word-level PRSS share of party `i` at identifier `query`: for each `T ∈ maxUnqualNotMem A i`,
evaluates `prfOracle family n (List.ofFn (keys T)) query`. -/
@[expose] def prssWordShare (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (n : ℕ)
    (keys : maxUnqual A → BitString n) (query : List Bool) (i : Party) :
    ReplicatedShare A (List Bool) i :=
  replicatedShareOfAdditive A
    (fun T => prfOracle family n (List.ofFn (keys T)) query) i

/-- Word-level PRSS secret at identifier `query`: XOR of `prfOracle` evaluations across all
`T ∈ maxUnqual A` (or `[]` on malformed queries `query.length ≠ n`). -/
@[expose] noncomputable def prssWordSecret (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (n : ℕ)
    (keys : maxUnqual A → BitString n) (query : List Bool) : List Bool :=
  if query.length = n then
    xorWords n (List.ofFn fun idx : Fin (maxUnqual A).card =>
      prfOracle family n (List.ofFn (keys ((maxUnqual A).equivFin.symm idx))) query)
  else []

/-- Exact non-interactive XOR reconstruction of `prssWordSecret` by any authorized coalition `s`:
for every `T ∈ maxUnqual A`, `s` reads `T`'s share from a member `i ∈ s \ T` and XORs all
recovered words. -/
theorem prssWord_reconstruct (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (n : ℕ)
    (keys : maxUnqual A → BitString n) (query : List Bool) {s : Finset Party}
    (hs : A.authorized s) :
    (if query.length = n then
      xorWords n (List.ofFn fun idx : Fin (maxUnqual A).card =>
        let T := (maxUnqual A).equivFin.symm idx
        let hex := exists_not_mem_of_authorized A hs T.val T.property
        let i : Party := Classical.choose hex
        have hi : i ∈ s ∧ i ∉ T.val := Classical.choose_spec hex
        prssWordShare family A n keys query i
          ⟨T.val, (mem_maxUnqualNotMem A i T.val).mpr ⟨T.property, hi.2⟩⟩)
    else []) = prssWordSecret family A n keys query := by
  simp [prssWordShare, replicatedShareOfAdditive, prssWordSecret]

/-- Real word-level PRSS experiment against coalition `B`: sample independent uniform `n`-bit keys
for all `T ∈ maxUnqual A`, hand `B`'s visible keys to `adversary`, and answer each query with
`prssWordSecret`. -/
@[expose] noncomputable def prssWordRealGame (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let keys ← ProbComp.uniform (maxUnqual A → BitString n)
  (adversary n (visibleKeysWord A B n keys)).run fun req =>
    pure (prssWordSecret family A n keys req.2)

/-- Ideal word-level PRSS experiment against coalition `B`: sample `B`'s visible keys and an
independent uniform random function `table : BitString n → BitString n`, answering each query with
`randomFunctionOracle n table`. -/
@[expose] noncomputable def prssWordIdealGame (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let keysVis ← BitString.sampleList ((visibleShares A B).card * n)
  let table ← ProbComp.uniform (BitString n → BitString n)
  (adversary n keysVis).run fun req =>
    pure (randomFunctionOracle n table req.2)

/-- Certified multi-key PRF reduction for word-level PRSS against coalition `B`: samples `B`'s
visible keys locally and simulates each secret query by XORing the visible PRF evaluations with
queries to all `|(hiddenShares A B)|` external PRF channels. -/
@[expose] noncomputable def prssWordToMultiKey (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) :
    MultiKeyDistinguisher (hiddenShares A B).card := fun n _ => do
  let keysVis ← ProbOracleComp.sample (BitString.sampleList ((visibleShares A B).card * n))
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      if req.2.length = n then do
        let hidXor ← xorQueryChannels n req.2 (List.finRange (hiddenShares A B).card)
        pure (xorWord
          (xorVisiblePrf family n keysVis req.2 (List.range (visibleShares A B).card))
          hidXor)
      else pure [])
    (adversary n keysVis)

/-- `prssWordToMultiKey` is oracle-PPT whenever `family` is polynomial-time and `adversary` is
oracle-PPT. -/
theorem isOraclePPT_prssWordToMultiKey {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (prssWordToMultiKey family A B adversary) :=
  isOraclePPT_sampleSimulate (Op := Unit) (opEnc := encFinEnum Unit)
    (tVis := (visibleShares A B).card) (tHid := (hiddenShares A B).card)
    (isOraclePPTOn_xorBranch (Op := Unit) (opEnc := encFinEnum Unit) hfamily
      (List.range (visibleShares A B).card) (List.finRange (hiddenShares A B).card))
    hadversary

private theorem eval_prssWordRealGame_eq_prfMultiRealGame
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prssWordRealGame family A B adversary n) =
      ProbComp.eval (prfMultiRealGame family (hiddenShares A B).card
        (prssWordToMultiKey family A B adversary) n) := by
  refine eval_wordRealGame_eq_prfMultiRealGame (n := n) A B
    (fun keys req => prssWordSecret family A n keys req.2) _ adversary
    fun keysHid keysVis ⟨_, query⟩ => ?_
  by_cases hq : query.length = n
  · simp only [hq, ↓reduceIte, prssWordSecret, OracleComp.interpret_bind,
      interpret_xorQueryChannels, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.pure_bind, xorVisiblePrf_eq_xorWords]
    congr 1
    have hrange : List.range (visibleShares A B).card =
        (List.finRange (visibleShares A B).card).map Fin.val := by
      apply List.ext_getElem <;> simp
    have hVlist : (List.range (visibleShares A B).card).map
        (fun idx => (prfOracle family n
          (keyBlock n idx (List.ofFn (BitString.blocksEquiv.symm keysVis))) query).take n) =
        (List.ofFn (visibleSet A B)).map
          (fun T =>
            prfOracle family n (List.ofFn (combineWordKeys A B keysVis keysHid T)) query) := by
      rw [hrange, List.map_map, List.ofFn_eq_map (f := visibleSet A B), List.map_map]
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, combineWordKeys_visible,
        take_prfOracle_keyBlock_blocksEquiv hlength keysVis k hq]
    have hHlist : (List.finRange (hiddenShares A B).card).map
        (fun j : Fin (hiddenShares A B).card =>
          (prfOracle family n
            (keyBlock n j.val (List.ofFn (BitString.blocksEquiv.symm keysHid))) query).take n) =
        (List.ofFn (hiddenSet A B)).map
          (fun T =>
            prfOracle family n (List.ofFn (combineWordKeys A B keysVis keysHid T)) query) := by
      rw [List.ofFn_eq_map (f := hiddenSet A B), List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, combineWordKeys_hidden,
        take_prfOracle_keyBlock_blocksEquiv hlength keysHid j hq]
    rw [hVlist, hHlist, ← xorWords_append (fun w hw => by
      rcases List.mem_map.mp hw with ⟨T, _, rfl⟩
      rw [prfOracle, ite_eq_left hq]
      exact (hlength _ _ (hq.trans List.length_ofFn.symm)).trans List.length_ofFn),
      ← List.map_append]
    have hperm := (perm_ofFn_maxUnqual_append A B).map
      (fun T => prfOracle family n (List.ofFn (combineWordKeys A B keysVis keysHid T)) query)
    simpa [List.map_ofFn, Function.comp_def] using xorWords_perm hperm
  · simp [prssWordSecret, hq]

private def xorBitString {n : ℕ} (a b : BitString n) : BitString n :=
  fun r => xor (a r) (b r)

private theorem ofFn_xorBitString {n : ℕ} (a b : BitString n) :
    List.ofFn (xorBitString a b) = xorWord (List.ofFn a) (List.ofFn b) := by
  apply List.ext_getElem
  · simp [xorWord]
  · intro i h1 h2
    simp [xorWord, xorBitString]

private def xorBitStringList {n : ℕ} : List (BitString n) → BitString n
  | [] => fun _ => false
  | x :: xs => xorBitString x (xorBitStringList xs)

private theorem ofFn_xorBitStringList {n : ℕ} (xs : List (BitString n)) :
    List.ofFn (xorBitStringList xs) = xorWords n (xs.map List.ofFn) := by
  induction xs with
  | nil =>
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [xorBitStringList]
  | cons x xs ih =>
    simp only [xorBitStringList, ofFn_xorBitString, ih, List.map_cons, xorWords_cons]

private theorem uniformOfFintype_map_xorTables {m n : ℕ} (hm : 0 < m)
    (shift : BitString n → BitString n) :
    (PMF.uniformOfFintype (Fin m → BitString n → BitString n)).map
        (fun tables x =>
          xorBitString (shift x) (xorBitStringList (List.ofFn fun j : Fin m => tables j x))) =
      PMF.uniformOfFintype (BitString n → BitString n) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let e := (Equiv.prodComm (Fin m' → BitString n → BitString n) (BitString n → BitString n)).trans
    (Fin.consEquiv fun _ : Fin (m' + 1) => BitString n → BitString n)
  let g (rest : Fin m' → BitString n → BitString n) (x : BitString n) :=
    xorBitString (shift x) (xorBitStringList (List.ofFn fun j : Fin m' => rest j x))
  calc (PMF.uniformOfFintype (Fin (m' + 1) → BitString n → BitString n)).map _
      = (PMF.uniformOfFintype (Fin m' → BitString n → BitString n)).bind fun rest =>
          (PMF.uniformOfFintype (BitString n → BitString n)).bind fun t0 =>
            PMF.pure fun x => xorBitString (g rest x) (t0 x) := by
        rw [PMF.map]
        relabel_uniform e.symm with tables
        congr 1
        funext x r
        simp only [e, g, Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
          Fin.consEquiv_symm_apply, Prod.swap, Fin.tail, List.ofFn_succ, xorBitStringList,
          xorBitString]
        cases shift x r <;> cases tables 0 x r <;> cases xorBitStringList _ r <;> rfl
    _ = (PMF.uniformOfFintype (Fin m' → BitString n → BitString n)).bind fun _ =>
          PMF.uniformOfFintype (BitString n → BitString n) := by
        congr 1 with rest : 1
        let inv := Function.Involutive.toPerm (fun t0 x => xorBitString (g rest x) (t0 x))
          fun t0 => funext fun x => funext fun r => by simp [xorBitString]
        rw [← PMF.bind_pure (PMF.uniformOfFintype (BitString n → BitString n))]
        relabel_uniform inv with t0
    _ = PMF.uniformOfFintype (BitString n → BitString n) := PMF.bind_const _ _

private theorem eval_prssWordIdealGame_eq_prfMultiIdealGame
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] {B : Finset Party}
    (hB : ¬ A.authorized B) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prssWordIdealGame A B adversary n) =
      ProbComp.eval (prfMultiIdealGame (hiddenShares A B).card
        (prssWordToMultiKey family A B adversary) n) := by
  have hm : 0 < (hiddenShares A B).card := Finset.card_pos.mpr (hiddenShares_nonempty A hB)
  simp only [prssWordIdealGame, prfMultiIdealGame, prssWordToMultiKey, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_simulate, ProbComp.eval_bind,
    ProbComp.eval_uniform, BitString.eval_sampleList, ProbOracleComp.eval_run, ProbComp.eval_pure]
  conv_rhs => rw [PMF.bind_comm]
  refine bind_congr_on_support (BitString.uniformList ((visibleShares A B).card * n)) _ _
    fun keysVis hkeys => ?_
  let shift (b : BitString n) := BitString.ofList n
    (xorVisiblePrf family n keysVis (List.ofFn b) (List.range (visibleShares A B).card))
  rw [← uniformOfFintype_map_xorTables hm shift, PMF.bind_map]
  congr 1 with tables : 1
  dsimp only [Function.comp_apply]
  congr 2
  funext ⟨_, query⟩
  by_cases hq : query.length = n
  · simp only [hq, ↓reduceIte, randomFunctionOracle, OracleComp.interpret_bind,
      interpret_xorQueryChannels, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.pure_bind, ofFn_xorBitString, ofFn_xorBitStringList]
    have hvisLen : (xorVisiblePrf family n keysVis query
        (List.range (visibleShares A B).card)).length = n := by
      rw [xorVisiblePrf_eq_xorWords]
      refine length_xorWords fun w hw => ?_
      rcases List.mem_map.mp hw with ⟨idx, hidx, rfl⟩
      have hk := length_keyBlock (BitString.length_of_mem_support_uniformList hkeys)
        (List.mem_range.mp hidx)
      simp [prfOracle, hq, (hlength _ _ (hq.trans hk.symm)).trans hk]
    rw [show List.ofFn (shift (BitString.ofList n query)) =
        xorVisiblePrf family n keysVis query (List.range (visibleShares A B).card) by
      simpa only [shift, BitString.ofFn_ofList hq] using BitString.ofFn_ofList hvisLen,
      List.map_ofFn, List.ofFn_eq_map]
    congr 2
    exact congrArg (xorWords n) (List.map_congr_left fun j _ =>
      by simp only [Function.comp_apply, List.take_of_length_le List.length_ofFn.le])
  · simp [randomFunctionOracle, hq]

/-- **Quantitative word-level PRSS security**: against any unauthorized coalition `B`, the
distinguishing advantage between `prssWordRealGame` and `prssWordIdealGame` is bounded by the sum
of `|(hiddenShares A B)|` single-key PRF advantages of the certified reduction
`prfMultiReduction family _ j (prssWordToMultiKey family A B adversary)`. -/
theorem prssWord_advantage_le {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] {B : Finset Party}
    (hB : ¬ A.authorized B) (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval (prssWordRealGame family A B adversary n))
        (ProbComp.eval (prssWordIdealGame A B adversary n)) ≤
      ∑ j ∈ Finset.range (hiddenShares A B).card,
        Game.advantage
          (ProbComp.eval (prfRealGame id family
            (prfMultiReduction family (hiddenShares A B).card j
              (prssWordToMultiKey family A B adversary)) n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction family (hiddenShares A B).card j
              (prssWordToMultiKey family A B adversary)) n)) := by
  rw [eval_prssWordRealGame_eq_prfMultiRealGame hlength A B adversary n,
    eval_prssWordIdealGame_eq_prfMultiIdealGame hlength A hB adversary n]
  exact advantage_prfMultiRealGame_prfMultiIdealGame_le hlength
    (prssWordToMultiKey family A B adversary) n

/-- **Single-hop threshold word-level PRSS bound**: for `(nParty, t)` threshold sharing and a
maximally corrupted coalition `|B| = t` (`t < nParty`), PRSS security reduces to a single PRF
advantage (`1` hop). -/
theorem prssWord_threshold_advantage_le_single {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {nParty t : ℕ} (ht : t < nParty) {B : Finset (Fin nParty)} (hcard : B.card = t)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prssWordRealGame family
          (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary n))
        (ProbComp.eval (prssWordIdealGame
          (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card 0
            (prssWordToMultiKey family
              (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary)) n))
        (ProbComp.eval (prfIdealGame id id
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card 0
            (prssWordToMultiKey family
              (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary)) n)) := by
  have hB : ¬ (AccessStructure.threshold (Fin nParty) (t + 1)).authorized B := by simp [hcard]
  have h1 := prssWord_advantage_le hlength (AccessStructure.threshold (Fin nParty) (t + 1))
    hB adversary n
  have hrange : Finset.range
      (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card = {0} := by
    rw [hiddenShares_threshold_card_eq_one (le_of_lt ht) hcard]
    rfl
  rw [hrange, Finset.sum_singleton] at h1
  exact h1

/-- **Asymptotic word-level PRSS security**: when `family` is a `PseudorandomFunction`, real
word-level PRSS is computationally indistinguishable from an ideal independent uniform secret
function against all oracle-PPT distinguishers corrupting any unauthorized coalition `B`. -/
theorem prssWord_indistinguishable {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family)
    (A : AccessStructure Party) [DecidablePred A.authorized] {B : Finset Party}
    (hB : ¬ A.authorized B) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prssWordRealGame family A B adversary n))
      (fun adversary n => ProbComp.eval (prssWordIdealGame A B adversary n))
      (IsOraclePPT encBool) := by
  intro adversary hadversary
  have hmulti := hfamily.multiKey_constantCount (hiddenShares A B).card
    (prssWordToMultiKey family A B adversary)
    (isOraclePPT_prssWordToMultiKey hfamily.polyTime A B hadversary)
  refine negligible_of_le hmulti fun n => le_of_eq ?_
  dsimp only
  rw [eval_prssWordRealGame_eq_prfMultiRealGame hfamily.length_eq A B adversary n,
    eval_prssWordIdealGame_eq_prfMultiIdealGame hfamily.length_eq A hB adversary n]

end WordPRSS

/-! ## Word-Level Non-Interactive PRZS -/

section WordPRZS

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- Adaptive word-level PRZS distinguisher: given the unary security parameter and `B`'s corrupted
visible keys, it queries `(i, x) : Party × List Bool` to receive party `i`'s `n`-bit PRZS share at
identifier `x` and outputs a bit. -/
abbrev PRZSWordAdversary (Party : Type) := ℕ → List Bool → WordOracleComp Party Bool

/-- Canonical nonzero Boolean weights for `(nParty, t)` threshold XOR-PRZS when `t + 2 ≤ nParty`:
assigns `true` to the two smallest parties outside `T`, and `false` everywhere else. -/
@[expose] def przsThresholdBoolWeights {nParty t : ℕ} (ht : t + 2 ≤ nParty)
    (T : maxUnqual (AccessStructure.threshold (Fin nParty) (t + 1))) (i : Fin nParty) : Bool :=
  decide (i = przsThresholdP1 ht T ∨ i = przsThresholdP2 ht T)

/-- `przsThresholdBoolWeights` is `false` on every party in `T`. -/
theorem przsThresholdBoolWeights_eq_false_of_mem {nParty t : ℕ} (ht : t + 2 ≤ nParty)
    (T : maxUnqual (AccessStructure.threshold (Fin nParty) (t + 1))) {i : Fin nParty}
    (hi : i ∈ T.val) :
    przsThresholdBoolWeights ht T i = false := by
  have h1 : i ≠ przsThresholdP1 ht T := fun h => przsThresholdP1_not_mem ht T (h ▸ hi)
  have h2 : i ≠ przsThresholdP2 ht T := fun h => przsThresholdP2_not_mem ht T (h ▸ hi)
  simp [przsThresholdBoolWeights, h1, h2]

/-- `przsThresholdBoolWeights` activates an even number (`2`) of parties for every `T`. -/
theorem przsThresholdBoolWeights_card_even {nParty t : ℕ} (ht : t + 2 ≤ nParty)
    (T : maxUnqual (AccessStructure.threshold (Fin nParty) (t + 1))) :
    ((Finset.univ : Finset (Fin nParty)).filter
      fun i => przsThresholdBoolWeights ht T i = true).card % 2 = 0 := by
  have hset : ((Finset.univ : Finset (Fin nParty)).filter
      fun i => przsThresholdBoolWeights ht T i = true) =
      {przsThresholdP1 ht T, przsThresholdP2 ht T} := by
    ext i
    simp [przsThresholdBoolWeights]
  rw [hset, Finset.card_pair (przsThresholdP2_ne_P1 ht T).symm]

/-- Constant list of visible key-block indices active for party `i` under Boolean weights `c`. -/
@[expose] noncomputable def przsVisIndices (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (c : maxUnqual A → Party → Bool)
    (i : Party) : List ℕ :=
  ((List.finRange (visibleShares A B).card).filter fun k => c (visibleSet A B k) i).map Fin.val

/-- Constant list of hidden PRF channel indices active for party `i` under Boolean weights `c`. -/
@[expose] noncomputable def przsHidChannels (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (c : maxUnqual A → Party → Bool)
    (i : Party) : List (Fin (hiddenShares A B).card) :=
  (List.finRange (hiddenShares A B).card).filter fun j => c (hiddenSet A B j) i

/-- Word-level non-interactive PRZS share of party `i` at identifier `query`: XOR of `prfOracle`
evaluations over all `T ∈ maxUnqual A` with `c T i = true` (or `[]` when `query.length ≠ n`).
When `∀ T i, i ∈ T.val → c T i = false`, every active `T` lies in `maxUnqualNotMem A i`, so party
`i` computes its share locally without interaction. -/
@[expose] noncomputable def przsWordShare (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (c : maxUnqual A → Party → Bool) (n : ℕ) (keys : maxUnqual A → BitString n)
    (i : Party) (query : List Bool) : List Bool :=
  if query.length = n then
    xorWords n (((List.ofFn (maxUnqual A).equivFin.symm).filter fun T => c T i).map fun T =>
      prfOracle family n (List.ofFn (keys T)) query)
  else []

/-- **Exact zero-XOR identity for real word-level PRZS**: whenever `c T` activates an even number
of parties for each `T ∈ maxUnqual A`, XORing `przsWordShare` across all parties yields the all-zero
word `List.replicate n false` for every valid `n`-bit identifier `query`. -/
theorem przsWord_xor_sum_eq_zero {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (c : maxUnqual A → Party → Bool)
    (hc_even : ∀ T : maxUnqual A,
      ((Finset.univ : Finset Party).filter fun i => c T i = true).card % 2 = 0)
    (n : ℕ) (keys : maxUnqual A → BitString n) {query : List Bool} (hq : query.length = n) :
    xorWords n ((List.ofFn (Fintype.equivFin Party).symm).map fun i =>
        przsWordShare family A c n keys i query) =
      List.replicate n false := by
  have hvalLen : ∀ T : maxUnqual A, (prfOracle family n (List.ofFn (keys T)) query).length = n := by
    intro T
    rw [prfOracle, ite_eq_left hq]
    exact (hlength _ _ (hq.trans List.length_ofFn.symm)).trans List.length_ofFn
  have hshare : ∀ i : Party, przsWordShare family A c n keys i query =
      xorWords n ((List.ofFn (maxUnqual A).equivFin.symm).map fun T =>
        if c T i then prfOracle family n (List.ofFn (keys T)) query
        else List.replicate n false) := fun i => by
    simp only [przsWordShare, hq, ↓reduceIte]
    exact xorWords_filter_eq_map_ite n _ (fun T => c T i) _ hvalLen
  simp_rw [hshare]
  rw [xorWords_map_comm]
  exact xorWords_of_forall_even n _ c _ hvalLen hc_even

/-- Ideal word-level PRZS oracle: combines `B`'s visible PRF evaluations with independent uniform
random tables on the hidden sets. -/
@[expose] noncomputable def przsWordIdealOracle (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (n : ℕ) (keysVis : List Bool)
    (tables : Fin (hiddenShares A B).card → BitString n → BitString n)
    (i : Party) (query : List Bool) : List Bool :=
  if query.length = n then
    xorWord
      (xorVisiblePrf family n keysVis query (przsVisIndices A B c i))
      (xorWords n ((przsHidChannels A B c i).map fun j => randomFunctionOracle n (tables j) query))
  else []

/-- **Exact zero-XOR identity for ideal word-level PRZS**: whenever `c T` activates an even number
of parties for each `T ∈ maxUnqual A`, XORing `przsWordIdealOracle` across all parties yields
`List.replicate n false` for every valid `n`-bit identifier `query`. -/
theorem przsWordIdeal_xor_sum_eq_zero {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool)
    (hc_even : ∀ T : maxUnqual A,
      ((Finset.univ : Finset Party).filter fun i => c T i = true).card % 2 = 0)
    (n : ℕ) {keysVis : List Bool} (hkeys : keysVis.length = (visibleShares A B).card * n)
    (tables : Fin (hiddenShares A B).card → BitString n → BitString n)
    {query : List Bool} (hq : query.length = n) :
    xorWords n ((List.ofFn (Fintype.equivFin Party).symm).map fun i =>
        przsWordIdealOracle family A B c n keysVis tables i query) =
      List.replicate n false := by
  let fVis : Fin (visibleShares A B).card → List Bool := fun k =>
    (prfOracle family n (keyBlock n k keysVis) query).take n
  let fHid : Fin (hiddenShares A B).card → List Bool := fun j =>
    randomFunctionOracle n (tables j) query
  have hfVisLen : ∀ k, (fVis k).length = n := fun k => by
    have hkLen := length_keyBlock hkeys k.isLt
    simp only [fVis, prfOracle, hq, ↓reduceIte]
    have hfam := (hlength _ _ (hq.trans hkLen.symm)).trans hkLen
    simp [hfam]
  have hfHidLen : ∀ j, (fHid j).length = n := fun j => by
    simp [fHid, randomFunctionOracle, hq]
  have hrewrite : ∀ i : Party, przsWordIdealOracle family A B c n keysVis tables i query =
      xorWord
        (xorWords n ((List.finRange (visibleShares A B).card).map fun k =>
          if c (visibleSet A B k) i then fVis k else List.replicate n false))
        (xorWords n ((List.finRange (hiddenShares A B).card).map fun j =>
          if c (hiddenSet A B j) i then fHid j else List.replicate n false)) := fun i => by
    simp only [przsWordIdealOracle, hq, ↓reduceIte, xorVisiblePrf_eq_xorWords, przsVisIndices,
      przsHidChannels, List.map_map]
    congr 1
    · exact xorWords_filter_eq_map_ite n _ (fun k => c (visibleSet A B k) i) fVis hfVisLen
    · exact xorWords_filter_eq_map_ite n _ (fun j => c (hiddenSet A B j) i) fHid hfHidLen
  simp_rw [hrewrite]
  rw [xorWords_map_xorWord]
  conv_lhs =>
    arg 1
    rw [xorWords_map_comm]
  conv_lhs =>
    arg 2
    rw [xorWords_map_comm]
  have hV0 := xorWords_of_forall_even n (List.finRange (visibleShares A B).card)
    (fun k i => c (visibleSet A B k) i) fVis hfVisLen (fun k => hc_even (visibleSet A B k))
  have hH0 := xorWords_of_forall_even n (List.finRange (hiddenShares A B).card)
    (fun j i => c (hiddenSet A B j) i) fHid hfHidLen (fun j => hc_even (hiddenSet A B j))
  rw [hV0, hH0, xorWord_replicate_false_left List.length_replicate]

/-- Real word-level PRZS experiment against coalition `B`. -/
@[expose] noncomputable def przsWordRealGame (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party)
    (n : ℕ) : ProbComp Bool := do
  let keys ← ProbComp.uniform (maxUnqual A → BitString n)
  (adversary n (visibleKeysWord A B n keys)).run fun req =>
    pure (przsWordShare family A c n keys req.1 req.2)

/-- Ideal word-level PRZS experiment against coalition `B`. -/
@[expose] noncomputable def przsWordIdealGame (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party)
    (n : ℕ) : ProbComp Bool := do
  let keysVis ← BitString.sampleList ((visibleShares A B).card * n)
  let tables ← ProbComp.uniform (Fin (hiddenShares A B).card → BitString n → BitString n)
  (adversary n keysVis).run fun req =>
    pure (przsWordIdealOracle family A B c n keysVis tables req.1 req.2)

/-- Certified multi-key PRF reduction for word-level PRZS against coalition `B`: samples `B`'s
visible keys locally and simulates each share query `(i, x)` by XORing party `i`'s active visible
PRF evaluations with queries to party `i`'s active hidden PRF channels. -/
@[expose] noncomputable def przsWordToMultiKey (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party) :
    MultiKeyDistinguisher (hiddenShares A B).card := fun n _ => do
  let keysVis ← ProbOracleComp.sample (BitString.sampleList ((visibleShares A B).card * n))
  ProbOracleComp.simulate
    (fun req : Party × List Bool =>
      if req.2.length = n then do
        let hidXor ← xorQueryChannels n req.2 (przsHidChannels A B c req.1)
        pure (xorWord
          (xorVisiblePrf family n keysVis req.2 (przsVisIndices A B c req.1))
          hidXor)
      else pure [])
    (adversary n keysVis)

/-- `przsWordToMultiKey` is oracle-PPT whenever `family` is polynomial-time and `adversary` is
oracle-PPT. -/
theorem isOraclePPT_przsWordToMultiKey {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool)
    {adversary : PRZSWordAdversary Party} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (przsWordToMultiKey family A B c adversary) := by
  let encCaller := encProd (encProd encUnary encBits) encBits
  have hhandler : IsOraclePPTOn (encStatelessHandlerCall encCaller (encFinite Party)) encBits
      (fun pair : ((ℕ × List Bool) × List Bool) × (Party × List Bool) =>
        if pair.2.2.length = pair.1.1.1 then do
          let hidXor ← xorQueryChannels pair.1.1.1 pair.2.2 (przsHidChannels A B c pair.2.1)
          pure (xorWord
            (xorVisiblePrf family pair.1.1.1 pair.1.2 pair.2.2 (przsVisIndices A B c pair.2.1))
            hidXor)
        else pure []) :=
    IsOraclePPTOn.finite_cases (tagEncoding := encFinite Party)
      (tag := fun pair : ((ℕ × List Bool) × List Bool) × (Party × List Bool) => pair.2.1)
      (branch := fun i pair =>
        if pair.2.2.length = pair.1.1.1 then do
          let hidXor ← xorQueryChannels pair.1.1.1 pair.2.2 (przsHidChannels A B c i)
          pure (xorWord
            (xorVisiblePrf family pair.1.1.1 pair.1.2 pair.2.2 (przsVisIndices A B c i))
            hidXor)
        else pure [])
      (by realize_ppt)
      fun i => isOraclePPTOn_xorBranch (Op := Party) (opEnc := encFinite Party) hfamily
        (przsVisIndices A B c i) (przsHidChannels A B c i)
  exact isOraclePPT_sampleSimulate (Op := Party) (opEnc := encFinite Party)
    (tVis := (visibleShares A B).card) (tHid := (hiddenShares A B).card) hhandler hadversary

private theorem eval_przsWordRealGame_eq_prfMultiRealGame
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party) (n : ℕ) :
    ProbComp.eval (przsWordRealGame family A B c adversary n) =
      ProbComp.eval (prfMultiRealGame family (hiddenShares A B).card
        (przsWordToMultiKey family A B c adversary) n) := by
  refine eval_wordRealGame_eq_prfMultiRealGame (n := n) A B
    (fun keys req => przsWordShare family A c n keys req.1 req.2) _ adversary
    fun keysHid keysVis ⟨i, query⟩ => ?_
  by_cases hq : query.length = n
  · simp only [hq, ↓reduceIte, przsWordShare, OracleComp.interpret_bind,
      interpret_xorQueryChannels, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.pure_bind, xorVisiblePrf_eq_xorWords, przsVisIndices, przsHidChannels, List.map_map]
    congr 1
    have hVlist :
        ((List.finRange (visibleShares A B).card).filter fun k => c (visibleSet A B k) i).map
          ((fun idx => (prfOracle family n
            (keyBlock n idx (List.ofFn (BitString.blocksEquiv.symm keysVis))) query).take n)
            ∘ Fin.val) =
        ((List.ofFn (visibleSet A B)).filter fun T => c T i).map
          (fun T =>
            prfOracle family n (List.ofFn (combineWordKeys A B keysVis keysHid T)) query) := by
      rw [List.ofFn_eq_map (f := visibleSet A B), List.filter_map, List.map_map]
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, combineWordKeys_visible,
        take_prfOracle_keyBlock_blocksEquiv hlength keysVis k hq]
    have hHlist :
        ((List.finRange (hiddenShares A B).card).filter fun j => c (hiddenSet A B j) i).map
          (fun j : Fin (hiddenShares A B).card =>
            (prfOracle family n
              (keyBlock n j.val (List.ofFn (BitString.blocksEquiv.symm keysHid))) query).take n) =
        ((List.ofFn (hiddenSet A B)).filter fun T => c T i).map
          (fun T =>
            prfOracle family n (List.ofFn (combineWordKeys A B keysVis keysHid T)) query) := by
      rw [List.ofFn_eq_map (f := hiddenSet A B), List.filter_map, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, combineWordKeys_hidden,
        take_prfOracle_keyBlock_blocksEquiv hlength keysHid j hq]
    rw [hVlist, hHlist, ← xorWords_append (fun w hw => by
      rcases List.mem_map.mp hw with ⟨T, _, rfl⟩
      rw [prfOracle, ite_eq_left hq]
      exact (hlength _ _ (hq.trans List.length_ofFn.symm)).trans List.length_ofFn),
      ← List.map_append, ← List.filter_append]
    exact xorWords_perm (((perm_ofFn_maxUnqual_append A B).filter (fun T => c T i)).map _)
  · simp [przsWordShare, hq]

private theorem eval_przsWordIdealGame_eq_prfMultiIdealGame
    (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party) (n : ℕ) :
    ProbComp.eval (przsWordIdealGame family A B c adversary n) =
      ProbComp.eval (prfMultiIdealGame (hiddenShares A B).card
        (przsWordToMultiKey family A B c adversary) n) := by
  simp only [przsWordIdealGame, prfMultiIdealGame, przsWordToMultiKey,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
    ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList,
    ProbOracleComp.eval_run, ProbComp.eval_pure]
  pmf_swap with tables keysVis
  congr 2
  funext ⟨i, query⟩
  by_cases hq : query.length = n
  · simp only [hq, ↓reduceIte, przsWordIdealOracle, OracleComp.interpret_bind,
      interpret_xorQueryChannels, OracleComp.interpret_pure, PMF.monad_bind_eq_bind,
      PMF.pure_bind]
    congr 2
    refine congrArg (xorWords n) (List.map_congr_left fun j _ => ?_)
    simp [randomFunctionOracle, hq]
  · simp [przsWordIdealOracle, hq]

/-- **Quantitative word-level PRZS security**: distinguishing `przsWordRealGame` from
`przsWordIdealGame` against coalition `B` is bounded by the sum of `|(hiddenShares A B)|`
single-key PRF advantages of the certified reduction
`prfMultiReduction family _ j (przsWordToMultiKey family A B c adversary)`. -/
theorem przsWord_advantage_le {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party) (n : ℕ) :
    Game.advantage (ProbComp.eval (przsWordRealGame family A B c adversary n))
        (ProbComp.eval (przsWordIdealGame family A B c adversary n)) ≤
      ∑ j ∈ Finset.range (hiddenShares A B).card,
        Game.advantage
          (ProbComp.eval (prfRealGame id family
            (prfMultiReduction family (hiddenShares A B).card j
              (przsWordToMultiKey family A B c adversary)) n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction family (hiddenShares A B).card j
              (przsWordToMultiKey family A B c adversary)) n)) := by
  rw [eval_przsWordRealGame_eq_prfMultiRealGame hlength A B c adversary n,
    eval_przsWordIdealGame_eq_prfMultiIdealGame family A B c adversary n]
  exact advantage_prfMultiRealGame_prfMultiIdealGame_le hlength
    (przsWordToMultiKey family A B c adversary) n

/-- **Single-hop threshold word-level PRZS bound**: for `(nParty, t)` threshold sharing with
`t + 2 ≤ nParty` and a maximally corrupted coalition `|B| = t`, PRZS with
`przsThresholdBoolWeights` reduces to a single PRF advantage (`1` hop). -/
theorem przsWord_threshold_advantage_le_single {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {nParty t : ℕ} (ht : t + 2 ≤ nParty) {B : Finset (Fin nParty)} (hcard : B.card = t)
    (adversary : PRZSWordAdversary (Fin nParty)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (przsWordRealGame family
          (AccessStructure.threshold (Fin nParty) (t + 1)) B
          (przsThresholdBoolWeights ht) adversary n))
        (ProbComp.eval (przsWordIdealGame family
          (AccessStructure.threshold (Fin nParty) (t + 1)) B
          (przsThresholdBoolWeights ht) adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card 0
            (przsWordToMultiKey family
              (AccessStructure.threshold (Fin nParty) (t + 1)) B
              (przsThresholdBoolWeights ht) adversary)) n))
        (ProbComp.eval (prfIdealGame id id
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card 0
            (przsWordToMultiKey family
              (AccessStructure.threshold (Fin nParty) (t + 1)) B
              (przsThresholdBoolWeights ht) adversary)) n)) := by
  have h1 := przsWord_advantage_le hlength (AccessStructure.threshold (Fin nParty) (t + 1)) B
    (przsThresholdBoolWeights ht) adversary n
  have hrange : Finset.range
      (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card = {0} := by
    rw [hiddenShares_threshold_card_eq_one (by omega) hcard]
    rfl
  rw [hrange, Finset.sum_singleton] at h1
  exact h1

/-- **Asymptotic word-level PRZS security**: when `family` is a `PseudorandomFunction`, real
word-level PRZS is computationally indistinguishable from ideal PRZS against all oracle-PPT
distinguishers corrupting coalition `B`. -/
theorem przsWord_indistinguishable {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (przsWordRealGame family A B c adversary n))
      (fun adversary n => ProbComp.eval (przsWordIdealGame family A B c adversary n))
      (IsOraclePPT encBool) := by
  intro adversary hadversary
  have hmulti := hfamily.multiKey_constantCount (hiddenShares A B).card
    (przsWordToMultiKey family A B c adversary)
    (isOraclePPT_przsWordToMultiKey hfamily.polyTime A B c hadversary)
  refine negligible_of_le hmulti fun n => le_of_eq ?_
  dsimp only
  rw [eval_przsWordRealGame_eq_prfMultiRealGame hfamily.length_eq A B c adversary n,
    eval_przsWordIdealGame_eq_prfMultiIdealGame family A B c adversary n]

end WordPRZS

end Cslib.Crypto.Protocols.SecretSharing
