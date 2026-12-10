/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordSecurity
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Word-Level ML-KEM Oracles, PPT Simulator, and Saved-Coin Replay Bridge

Defines the word-level `MLKEMTransform` random-oracle IND-CCA2 experiment
(`mlkemRomIndCcaGameWord`, `MLKEMROMINDCCA`), proves polynomial-time oracle simulation
(`isOraclePPT_mlkemToFoWordAdversary`), and establishes the `MLKEMRepresents` state-bridge
lemmas (`represents_mlkemWordRO_G`, `represents_mlkemWordRO_J`, `eval_mlkemRomIndCcaGameWord_eq`,
`run_interpret_mlkemToFoWord`).

## Main definitions

* `Cslib.Crypto.MLKEM.MLKEMWordRO`, `Cslib.Crypto.MLKEM.MLKEMWordOp`: word-level random-oracle
  and CCA adversary operations.
* `Cslib.Crypto.MLKEM.mlkemWordRO`, `Cslib.Crypto.MLKEM.mlkemKeyGenWord`,
  `Cslib.Crypto.MLKEM.mlkemEncapsWord`, `Cslib.Crypto.MLKEM.mlkemDecapsWord`,
  `Cslib.Crypto.MLKEM.mlkemCcaWordOracle`: word-level `MLKEMTransform` algorithms and oracles.
* `Cslib.Crypto.MLKEM.mlkemRomIndCcaGameWord`, `Cslib.Crypto.MLKEM.MLKEMROMINDCCA`:
  word-level ROM IND-CCA2 experiment and indistinguishability definition.
* `Cslib.Crypto.MLKEM.mlkemToFoWordHandler`, `Cslib.Crypto.MLKEM.mlkemToFoWordAdversary`:
  PPT simulator reducing `MLKEMWordOp` adversaries to `CCAOp`.
* `Cslib.Crypto.MLKEM.MLKEMRepresents`, `Cslib.Crypto.MLKEM.MLKEMReplays`,
  `Cslib.Crypto.MLKEM.mlkemSavedCoinAdversary`: saved-coin replay bridge.

## Main results

* `Cslib.Crypto.MLKEM.isOraclePPT_mlkemToFoWordAdversary`: polynomial-time simulation of
  `mlkemToFoWordAdversary`.
* `Cslib.Crypto.MLKEM.exists_mlkemSavedCoins`: existence of a saved-coin `MultiTapePTM`
  replay witness for any uniform strict oracle PPT adversary.
* `Cslib.Crypto.MLKEM.eval_mlkemRomIndCcaGameWord_eq`: equality between the word-level
  experiment and the typed `mlkemRoIndCcaGame` under `mlkemSavedCoinAdversary`.
* `Cslib.Crypto.MLKEM.run_interpret_mlkemToFoWord`: monadic replay identity for
  `mlkemToFoWordAdversary`.
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

namespace Cslib.Crypto.MLKEM

/-- The two random oracles of the word-level `MLKEMTransform` experiment: `G(m ‖ H(pk))` and
`J(z ‖ c)`. -/
inductive MLKEMWordRO where
  /-- Key/coin derivation oracle `G`. -/
  | G
  /-- Implicit-rejection oracle `J`. -/
  | J
  deriving DecidableEq

instance : Fintype MLKEMWordRO := ⟨{.G, .J}, fun x => by cases x <;> simp⟩

/-- Oracle operations of a word-level `MLKEMTransform` ROM IND-CCA2 adversary. -/
inductive MLKEMWordOp where
  /-- Query `G`. -/
  | G
  /-- Query `J`. -/
  | J
  /-- Query decapsulation. -/
  | decaps
  deriving DecidableEq

instance : Fintype MLKEMWordOp := ⟨{.G, .J, .decaps}, fun x => by cases x <;> simp⟩

instance : FinEnum MLKEMWordOp :=
  FinEnum.ofList [.G, .J, .decaps] (fun x => by cases x <;> simp)

/-- Canonical framed encoding of a pair `(a, b) : List Bool × List Bool`. -/
abbrev encMLKEMPair : List Bool × List Bool ↪ List Bool := encProd encBits encBits

/-- Total decoder for `encMLKEMPair`. -/
@[expose] def mlkemPairDecoder : Decoder encMLKEMPair := Decoder.bits.pair Decoder.bits

/-- Word-level `G` query domain test: canonical `encMLKEMPair (m, h)` with `|m| = msgLen n` and
`|h| = hkLen n`. -/
@[expose] def isMLKEMGQuery (P : WordPKE) (hkLen : ℕ → ℕ) (n : ℕ) (w : List Bool) : Bool :=
  let p := mlkemPairDecoder.decode w
  encMLKEMPair p == w && p.1.length == P.msgLen n && p.2.length == hkLen n

/-- Word-level `J` query domain test: canonical `encMLKEMPair (z, c)` with `|z| = seedLen n` and
`|c| ≤ ctLen n`. -/
@[expose] def isMLKEMJQuery (P : WordPKE) (seedLen : ℕ → ℕ) (n : ℕ) (w : List Bool) : Bool :=
  let p := mlkemPairDecoder.decode w
  encMLKEMPair p == w && p.1.length == seedLen n && decide (p.2.length ≤ P.ctLen n)

/-- Word caches for `G` (`gCache`) and `J` (`jCache`). -/
abbrev MLKEMWordCache : Type :=
  List ((List Bool × List Bool) × (List Bool × List Bool)) ×
    List ((List Bool × List Bool) × List Bool)

/-- Encoding of `MLKEMWordCache`. -/
abbrev encMLKEMWordCache : MLKEMWordCache ↪ List Bool :=
  encProd (encMemoCache encMLKEMPair encMLKEMPair) (encMemoCache encMLKEMPair encBits)

/-- Lazily sampled `(G, J)` word random oracles at parameter `n`. -/
@[expose] noncomputable def mlkemWordRO (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (request : MLKEMWordRO × List Bool) (st : MLKEMWordCache) :
    ProbComp (List Bool × MLKEMWordCache) :=
  match request with
  | (.G, w) =>
    if isMLKEMGQuery P hkLen n w then do
      let (kr, g') ← memoize (fun _ => do
        let k ← BitString.sampleList (keyLen n)
        let r ← BitString.sampleList (P.coinLen n)
        pure (k, r))
        (mlkemPairDecoder.decode w) st.1
      return (encMLKEMPair kr, (g', st.2))
    else pure ([], st)
  | (.J, w) =>
    if isMLKEMJQuery P seedLen n w then do
      let (k, j') ← memoize (fun _ => BitString.sampleList (keyLen n))
        (mlkemPairDecoder.decode w) st.2
      return (k, (st.1, j'))
    else pure ([], st)

/-- Run a word program against `mlkemWordRO`. -/
@[expose] noncomputable def withMLKEMRO (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    {α : Type} (prog : WordOracleComp MLKEMWordRO α) : StateT MLKEMWordCache ProbComp α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (mlkemWordRO P hkLen seedLen keyLen n)) prog

/-- Word-level `MLKEMTransform.keyGenWith`: samples `(pk, sk) ← P.keyGen n` and seed `z`. -/
@[expose] noncomputable def mlkemKeyGenWord (P : WordPKE) (seedLen : ℕ → ℕ)
    (H : ℕ → List Bool → List Bool) (n : ℕ) :
    ProbComp (List Bool ×
      MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let (pk, sk) ← P.keyGen n
  let z ← BitString.sampleList (seedLen n)
  return (pk, { sk := sk, pk := pk, pkHash := H n pk, seed := z })

/-- Word-level `MLKEMTransform.encapsWith`: samples `m`, queries `(K, r) = G(m, H(pk))`, and
outputs `(Enc(pk, m; r), K)`. -/
@[expose] noncomputable def mlkemEncapsWord (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool) :
    WordOracleComp MLKEMWordRO (List Bool × List Bool) := do
  let m ← ProbOracleComp.sample (BitString.sampleList (P.msgLen n))
  let w ← ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
    (.G, encMLKEMPair (m, H n pk))
  let (k, r) := mlkemPairDecoder.decode w
  return (P.encDet n pk m (r.take (P.coinLen n)), k.take (keyLen n))

/-- Word-level `MLKEMTransform.decapsWith`: rejects words longer than `ctLen n`, decrypts with
`(P.toExplicitCoin n).dec`, checks re-encryption against `G(m', H(pk))`, and rejects implicitly
via `J(z, c)`. -/
@[expose] noncomputable def mlkemDecapsWord (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (dk : MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool))
    (c : List Bool) :
    WordOracleComp MLKEMWordRO (Option (List Bool)) :=
  if c.length ≤ P.ctLen n then
    match (P.toExplicitCoin n).dec dk.sk c with
    | none =>
      (some ∘ List.take (keyLen n)) <$>
        ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
          (.J, encMLKEMPair (dk.seed, c))
    | some m' => do
      let w ← ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
        (.G, encMLKEMPair (m', dk.pkHash))
      let (k', r') := mlkemPairDecoder.decode w
      if P.encDet n dk.pk m' (r'.take (P.coinLen n)) = c then
        return some (k'.take (keyLen n))
      else
        (some ∘ List.take (keyLen n)) <$>
          ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
            (.J, encMLKEMPair (dk.seed, c))
  else pure none

/-- Adversary oracle handler in `mlkemRomIndCcaGameWord` with challenge puncturing at `cStar`. -/
@[expose] noncomputable def mlkemCcaWordOracle (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (dk : MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool))
    (cStar : List Bool) (request : MLKEMWordOp × List Bool) :
    StateT MLKEMWordCache ProbComp (List Bool) :=
  match request with
  | (.G, w) => mlkemWordRO P hkLen seedLen keyLen n (.G, w)
  | (.J, w) => mlkemWordRO P hkLen seedLen keyLen n (.J, w)
  | (.decaps, c) =>
    if c = cStar then pure []
    else encOption encBits <$>
      withMLKEMRO P hkLen seedLen keyLen n (mlkemDecapsWord P keyLen n dk c)

/-- **The word-level ROM IND-CCA2 experiment for `MLKEMTransform`** (`[NISTFIPS203]`). -/
@[expose] noncomputable def mlkemRomIndCcaGameWord (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool)
    (b : Bool) (n : ℕ) : ProbComp Bool := do
  let (pk, dk) ← mlkemKeyGenWord P seedLen H n
  let ((cStar, kReal), st) ← (withMLKEMRO P hkLen seedLen keyLen n
    (mlkemEncapsWord P H keyLen n pk)).run ([], [])
  let kRand ← BitString.sampleList (keyLen n)
  let (guess, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (mlkemCcaWordOracle P hkLen seedLen keyLen n dk cStar))
    (A n (Encryption.encKEMChallenge (pk, if b then kRand else kReal, cStar)))).run st
  return guess

/-- **Random-oracle IND-CCA2 security of the word-level `MLKEMTransform` family** against
uniform strict oracle PPT adversaries. -/
@[expose] def MLKEMROMINDCCA (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A false n))
    (fun A n => ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A true n))
    (IsOraclePPT encBool)

/-- Total decoder for `Encryption.encKEMChallenge` bitstring words. -/
@[expose] def mlkemChallengeDecoder : Decoder Encryption.encKEMChallenge :=
  Decoder.bits.pair (Decoder.bits.pair Decoder.bits)

/-- Open handler translating `MLKEMWordOp` calls into `CCAOp` calls for `WordPKE.romIndCcaGameWord`:
queries `G(m)` and `H(false, m, Enc(pk, m; r))` when `h = H(pk)`, and uses private caches for
`G(m, h ≠ H(pk))` and `J`. -/
@[expose] noncomputable def mlkemToFoWordHandler (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (caller : ℕ × List Bool) (request : MLKEMWordOp × List Bool)
    (st : MLKEMWordCache) : WordOracleComp CCAOp (List Bool × MLKEMWordCache) :=
  let n := caller.1
  let pk := (mlkemChallengeDecoder.decode caller.2).1
  match request with
  | (.G, w) =>
    if isMLKEMGQuery P hkLen n w then
      let mh := mlkemPairDecoder.decode w
      if mh.2 == H n pk then do
        let r ← List.take (P.coinLen n) <$>
          ProbOracleComp.query (spec := fun _ : CCAOp × List Bool => List Bool) (.G, mh.1)
        let k ← List.take (keyLen n) <$>
          ProbOracleComp.query (spec := fun _ : CCAOp × List Bool => List Bool)
            (.H, encHQuery (false, mh.1, P.encDet n pk mh.1 r))
        return (encMLKEMPair (k, r), st)
      else
        ProbOracleComp.sample do
          let (kr, g') ← memoize (fun _ => do
            let k ← BitString.sampleList (keyLen n)
            let r ← BitString.sampleList (P.coinLen n)
            pure (k, r))
            mh st.1
          return (encMLKEMPair kr, (g', st.2))
    else ProbOracleComp.sample (pure ([], st))
  | (.J, w) =>
    if isMLKEMJQuery P seedLen n w then
      ProbOracleComp.sample do
        let (k, j') ← memoize (fun _ => BitString.sampleList (keyLen n))
          (mlkemPairDecoder.decode w) st.2
        return (k, (st.1, j'))
    else ProbOracleComp.sample (pure ([], st))
  | (.decaps, c) => do
    let reply ← List.take (keyLen n + 1) <$>
      ProbOracleComp.query (spec := fun _ : CCAOp × List Bool => List Bool) (.decaps, c)
    return (reply, st)

/-- `CCAOp` adversary wrapping an `MLKEMWordOp` adversary via `mlkemToFoWordHandler`. -/
@[expose] noncomputable def mlkemToFoWordAdversary (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool) :
    ℕ → List Bool → WordOracleComp CCAOp Bool := fun n ch => do
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch))) (A n ch)).run ([], [])
  return res.1

private def MLKEMWordCachesBounded (V : ℕ) (st : MLKEMWordCache) : Prop :=
  (∀ e ∈ st.1, (encMLKEMPair e.2).length ≤ 3 * V + 2) ∧ (∀ e ∈ st.2, e.2.length ≤ V)

private theorem length_encMLKEMWordCache (st : MLKEMWordCache) :
    (encMLKEMWordCache st).length =
      2 * (encMemoCache encMLKEMPair encMLKEMPair st.1).length +
        (encMemoCache encMLKEMPair encBits st.2).length + 1 := by
  simp only [encMLKEMWordCache, length_encProd]
  ring

private theorem mlkemToFoWordHandler_G_support (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (caller : ℕ × List Bool) (w : List Bool)
    (st : MLKEMWordCache) {V : ℕ} (hcoin : P.coinLen caller.1 ≤ V) (hkey : keyLen caller.1 ≤ V)
    (hinv : MLKEMWordCachesBounded V st) (res1 : List Bool) (res2 : MLKEMWordCache)
    (hresult : (res1, res2) ∈
      OracleComp.support (mlkemToFoWordHandler P H hkLen seedLen keyLen caller (.G, w) st)) :
    MLKEMWordCachesBounded V res2 ∧ res1.length ≤ 8 * w.length + 12 * V + 14 ∧
      (encMLKEMWordCache res2).length ≤
        (encMLKEMWordCache st).length + 8 * w.length + 12 * V + 14 := by
  obtain ⟨n, ch⟩ := caller
  dsimp only [mlkemToFoWordHandler] at hresult
  split_ifs at hresult with hG hpk
  · simp only [OracleComp.supportWith_bind, OracleComp.supportWith_map,
      OracleComp.supportWith_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hresult
    obtain ⟨r, ⟨r0, _, rfl⟩, k, ⟨k0, _, rfl⟩, hEq⟩ := hresult
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
    refine ⟨hinv, ?_, by lia⟩
    simp only [encMLKEMPair, length_encProd, encBits_apply]
    have hk : (List.take (keyLen n) k0).length ≤ V := (List.length_take_le _ _).trans hkey
    have hr : (List.take (P.coinLen n) r0).length ≤ V := (List.length_take_le _ _).trans hcoin
    lia
  · rw [ProbOracleComp.support_sample, ProbComp.eval_bind] at hresult
    obtain ⟨⟨kr, g'⟩, hg', hres⟩ := (PMF.mem_support_bind_iff _ _ _).mp hresult
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
    rw [ProbComp.eval_memoize] at hg'
    obtain ⟨hval, hg'', hgrow⟩ := memoize_call_size_le encMLKEMPair encMLKEMPair
      (fun _ => ProbComp.eval (do
        let k ← BitString.sampleList (keyLen n)
        let r ← BitString.sampleList (P.coinLen n)
        pure (k, r)))
      (mlkemPairDecoder.decode w) st.1 (3 * V + 2) hinv.1
      (fun p hp => by
        rw [ProbComp.eval_bind] at hp
        obtain ⟨k, hk, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
        rw [ProbComp.eval_bind] at hp
        obtain ⟨r, hr, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
        rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
        rw [BitString.eval_sampleList] at hk hr; subst hp
        simp only [encMLKEMPair, length_encProd, encBits_apply,
          BitString.length_of_mem_support_uniformList hk,
          BitString.length_of_mem_support_uniformList hr]; lia)
      (kr, g') hg'
    have hweq : encMLKEMPair (mlkemPairDecoder.decode w) = w := by
      unfold isMLKEMGQuery at hG; simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact hG.1.1
    rw [hweq] at hgrow
    refine ⟨⟨hg'', hinv.2⟩, by lia, ?_⟩
    rw [length_encMLKEMWordCache, length_encMLKEMWordCache]; dsimp only; lia
  · rw [ProbOracleComp.support_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hresult
    exact ⟨hinv, by simp, by lia⟩

private theorem mlkemToFoWordHandler_J_support (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (caller : ℕ × List Bool) (w : List Bool)
    (st : MLKEMWordCache) {V : ℕ} (hkey : keyLen caller.1 ≤ V)
    (hinv : MLKEMWordCachesBounded V st) (res1 : List Bool) (res2 : MLKEMWordCache)
    (hresult : (res1, res2) ∈
      OracleComp.support (mlkemToFoWordHandler P H hkLen seedLen keyLen caller (.J, w) st)) :
    MLKEMWordCachesBounded V res2 ∧ res1.length ≤ 8 * w.length + 12 * V + 14 ∧
      (encMLKEMWordCache res2).length ≤
        (encMLKEMWordCache st).length + 8 * w.length + 12 * V + 14 := by
  obtain ⟨n, ch⟩ := caller
  dsimp only [mlkemToFoWordHandler] at hresult
  split_ifs at hresult with hJ
  · rw [ProbOracleComp.support_sample, ProbComp.eval_bind] at hresult
    obtain ⟨⟨k', j'⟩, hj', hres⟩ := (PMF.mem_support_bind_iff _ _ _).mp hresult
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hres
    rw [ProbComp.eval_memoize] at hj'
    obtain ⟨hval, hj'', hgrow⟩ := memoize_call_size_le encMLKEMPair encBits
      (fun _ => ProbComp.eval (BitString.sampleList (keyLen n)))
      (mlkemPairDecoder.decode w) st.2 V (by simpa only [encBits_apply] using hinv.2)
      (fun v hv => by
        rw [BitString.eval_sampleList] at hv
        simpa only [encBits_apply, BitString.length_of_mem_support_uniformList hv] using hkey)
      (res1, j') hj'
    have hweq : encMLKEMPair (mlkemPairDecoder.decode w) = w := by
      unfold isMLKEMJQuery at hJ; simp only [Bool.and_eq_true, beq_iff_eq] at hJ; exact hJ.1.1
    simp only [encBits_apply, hweq] at hval hj'' hgrow
    refine ⟨⟨hinv.1, hj''⟩, by lia, ?_⟩
    rw [length_encMLKEMWordCache, length_encMLKEMWordCache]; dsimp only; lia
  · rw [ProbOracleComp.support_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hresult
    exact ⟨hinv, by simp, by lia⟩

private theorem mlkemToFoWordHandler_support (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (caller : ℕ × List Bool) (request : MLKEMWordOp × List Bool)
    (st : MLKEMWordCache) {V : ℕ} (hcoin : P.coinLen caller.1 ≤ V) (hkey : keyLen caller.1 ≤ V)
    (hinv : MLKEMWordCachesBounded V st) (result : List Bool × MLKEMWordCache)
    (hresult : result ∈
      OracleComp.support (mlkemToFoWordHandler P H hkLen seedLen keyLen caller request st)) :
    MLKEMWordCachesBounded V result.2 ∧
      result.1.length ≤ 8 * request.2.length + 12 * V + 14 ∧
      (encMLKEMWordCache result.2).length ≤
        (encMLKEMWordCache st).length + 8 * request.2.length + 12 * V + 14 := by
  obtain ⟨op, w⟩ := request
  rcases result with ⟨res1, res2⟩
  cases op with
  | G =>
    exact mlkemToFoWordHandler_G_support P H hkLen seedLen keyLen caller w st
      hcoin hkey hinv res1 res2 hresult
  | J =>
    exact mlkemToFoWordHandler_J_support P H hkLen seedLen keyLen caller w st
      hkey hinv res1 res2 hresult
  | decaps =>
    dsimp only [mlkemToFoWordHandler] at hresult
    simp only [OracleComp.supportWith_bind, OracleComp.supportWith_map,
      OracleComp.supportWith_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hresult
    obtain ⟨reply, ⟨r0, _, rfl⟩, hEq⟩ := hresult
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
    have hl : (List.take (keyLen caller.1 + 1) r0).length ≤ V + 1 :=
      (List.length_take_le _ _).trans (Nat.succ_le_succ hkey)
    exact ⟨hinv, by lia, by lia⟩

private theorem isOraclePPTOn_mlkemToFoWordHandler_G {P : WordPKE} (hP : P.IsEfficient)
    {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ}
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hkey : ComputableInPolyTime keyLen encUnary encUnary) :
    let hEnc := encHandlerCall (encProd encUnary encBits) (encFinEnum MLKEMWordOp) encMLKEMWordCache
    IsOraclePPTOn hEnc (encProd encBits encMLKEMWordCache)
      (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
        mlkemToFoWordHandler P H hkLen seedLen keyLen x.1 (.G, x.2.1.2) x.2.2) := by
  have ⟨hmsgLen, hcoinLen, _, _, hencDet, _⟩ := hP
  have := mlkemPairDecoder.computableInPolyTime
  have := mlkemChallengeDecoder.computableInPolyTime
  have hisG : ComputableInPolyTime (fun x : ℕ × List Bool => isMLKEMGQuery P hkLen x.1 x.2)
      (encProd encUnary encBits) encBool := by
    unfold isMLKEMGQuery
    have hcanon : ComputableInPolyTime
        (fun x : ℕ × List Bool => encMLKEMPair (mlkemPairDecoder.decode x.2) == x.2)
        (encProd encUnary encBits) encBool := ComputableInPolyTime.beq (by polytime) (by polytime)
    exact (hcanon.bool_and' (by polytime)).bool_and' (by polytime)
  let hEnc := encHandlerCall (encProd encUnary encBits) (encFinEnum MLKEMWordOp) encMLKEMWordCache
  dsimp only [mlkemToFoWordHandler]
  have hcondG : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
        isMLKEMGQuery P hkLen x.1.1 x.2.1.2) hEnc encBool :=
    hisG.comp (g := fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
      (x.1.1, x.2.1.2)) (by polytime)
  refine IsOraclePPTOn.cond hcondG ?_ ?_
  · have hcondpk : ComputableInPolyTime
        (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
          (mlkemPairDecoder.decode x.2.1.2).2 ==
            H x.1.1 (mlkemChallengeDecoder.decode x.1.2).1) hEnc encBool :=
      ComputableInPolyTime.beq (by polytime) (by polytime)
    refine IsOraclePPTOn.cond hcondpk ?_ ?_
    · refine IsOraclePPTOn.bind_with
        (IsOraclePPTOn.query_take CCAOp.G (by polytime) (by polytime)) ?_
      refine IsOraclePPTOn.bind_with (IsOraclePPTOn.query_take CCAOp.H (by
        have harg : ComputableInPolyTime
            (fun p : ((ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache) ×
                List Bool =>
              (false, (mlkemPairDecoder.decode p.1.2.1.2).1,
                P.encDet p.1.1.1 (mlkemChallengeDecoder.decode p.1.1.2).1
                  (mlkemPairDecoder.decode p.1.2.1.2).1 p.2))
            (encProd hEnc encBits) encHQuery := by polytime
        exact harg.encoding_comp) (by polytime)) ?_
      exact (by polytime : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache) ×
            List Bool) × List Bool =>
          (encMLKEMPair (q.2, q.1.2), q.1.1.2.2))
        (encProd (encProd hEnc encBits) encBits) (encProd encBits encMLKEMWordCache)
        ).isOraclePPTOn
    · have hm : IsPPTOn hEnc (encProd encBits encMLKEMWordCache)
          (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache => do
            let (kr, g') ← memoize (fun _ => do
              let k ← BitString.sampleList (keyLen x.1.1)
              let r ← BitString.sampleList (P.coinLen x.1.1)
              pure (k, r))
              (mlkemPairDecoder.decode x.2.1.2) x.2.2.1
            return (encMLKEMPair kr, (g', x.2.2.2))) := by
        have hmem := IsPPTOn.memoize (input := hEnc) (keyEncoding := encMLKEMPair)
          (valueEncoding := encMLKEMPair)
          (compute := fun x _ => do
            let k ← BitString.sampleList (keyLen x.1.1)
            let r ← BitString.sampleList (P.coinLen x.1.1)
            pure (k, r))
          (query := fun x => mlkemPairDecoder.decode x.2.1.2)
          (cache := fun x => x.2.2.1) (by ppt) (by polytime) (by polytime)
        exact (hmem.map_with (f := fun x p => (encMLKEMPair p.1, (p.2, x.2.2.2)))
          (by polytime)).congr fun x => by simp [bind_pure_comp]
      exact hm.isOraclePPTOn
  · exact (by polytime : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache => ([], x.2.2))
      hEnc (encProd encBits encMLKEMWordCache)).isOraclePPTOn

private theorem isOraclePPTOn_mlkemToFoWordHandler_J {P : WordPKE} (hP : P.IsEfficient)
    (H : ℕ → List Bool → List Bool) (hkLen : ℕ → ℕ)
    {seedLen keyLen : ℕ → ℕ} (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkey : ComputableInPolyTime keyLen encUnary encUnary) :
    let hEnc := encHandlerCall (encProd encUnary encBits) (encFinEnum MLKEMWordOp) encMLKEMWordCache
    IsOraclePPTOn hEnc (encProd encBits encMLKEMWordCache)
      (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
        mlkemToFoWordHandler P H hkLen seedLen keyLen x.1 (.J, x.2.1.2) x.2.2) := by
  have ⟨_, _, hctLen, _, _, _⟩ := hP
  have := mlkemPairDecoder.computableInPolyTime
  have hisJ : ComputableInPolyTime (fun x : ℕ × List Bool => isMLKEMJQuery P seedLen x.1 x.2)
      (encProd encUnary encBits) encBool := by
    unfold isMLKEMJQuery
    have hcanon : ComputableInPolyTime
        (fun x : ℕ × List Bool => encMLKEMPair (mlkemPairDecoder.decode x.2) == x.2)
        (encProd encUnary encBits) encBool := ComputableInPolyTime.beq (by polytime) (by polytime)
    exact (hcanon.bool_and' (by polytime)).bool_and' (by polytime)
  let hEnc := encHandlerCall (encProd encUnary encBits) (encFinEnum MLKEMWordOp) encMLKEMWordCache
  dsimp only [mlkemToFoWordHandler]
  have hcondJ : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
        isMLKEMJQuery P seedLen x.1.1 x.2.1.2) hEnc encBool :=
    hisJ.comp (g := fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
      (x.1.1, x.2.1.2)) (by polytime)
  refine IsOraclePPTOn.cond hcondJ ?_ ?_
  · have hm : IsPPTOn hEnc (encProd encBits encMLKEMWordCache)
        (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache => do
          let (k, j') ← memoize (fun _ => BitString.sampleList (keyLen x.1.1))
            (mlkemPairDecoder.decode x.2.1.2) x.2.2.2
          return (k, (x.2.2.1, j'))) := by
      have hmem := IsPPTOn.memoize (input := hEnc) (keyEncoding := encMLKEMPair)
        (valueEncoding := encBits)
        (compute := fun x _ => BitString.sampleList (keyLen x.1.1))
        (query := fun x => mlkemPairDecoder.decode x.2.1.2)
        (cache := fun x => x.2.2.2) (by ppt) (by polytime) (by polytime)
      exact (hmem.map_with (f := fun x p => (p.1, (x.2.2.1, p.2)))
        (by polytime)).congr fun x => by simp [bind_pure_comp]
    exact hm.isOraclePPTOn
  · exact (by polytime : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache => ([], x.2.2))
      hEnc (encProd encBits encMLKEMWordCache)).isOraclePPTOn

/-- **Polynomial-time reduction wrapper**: if `A` is a uniform strict oracle PPT adversary
against `MLKEMWordOp`, then `mlkemToFoWordAdversary P H hkLen seedLen keyLen A` is a uniform
strict oracle PPT adversary against `CCAOp`. -/
theorem isOraclePPT_mlkemToFoWordAdversary {P : WordPKE} (hP : P.IsEfficient)
    {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ}
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkey : ComputableInPolyTime keyLen encUnary encUnary)
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) := by
  have ⟨_, hcoinLen, _, _, _, _⟩ := hP
  let hEnc := encHandlerCall (encProd encUnary encBits)
    (encFinEnum MLKEMWordOp) encMLKEMWordCache
  have hHandler : IsOraclePPTOn hEnc (encProd encBits encMLKEMWordCache)
      (fun x : (ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache =>
        mlkemToFoWordHandler P H hkLen seedLen keyLen x.1 x.2.1 x.2.2) := by
    refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum MLKEMWordOp)
      (tag := fun x => x.2.1.1)
      (branch := fun op x => mlkemToFoWordHandler P H hkLen seedLen keyLen x.1 (op, x.2.1.2) x.2.2)
      (by polytime) ?_).congr fun x _ _ _ => rfl
    intro op
    cases op with
    | G => exact isOraclePPTOn_mlkemToFoWordHandler_G hP hH hhk hkey
    | J => exact isOraclePPTOn_mlkemToFoWordHandler_J hP H hkLen hseed hkey
    | decaps =>
      dsimp only [mlkemToFoWordHandler]
      refine IsOraclePPTOn.bind_with
        (IsOraclePPTOn.query_take CCAOp.decaps (by polytime) (by polytime)) ?_
      exact (by polytime : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (MLKEMWordOp × List Bool) × MLKEMWordCache) × List Bool =>
          (p.2, p.1.2.2))
        (encProd hEnc encBits) (encProd encBits encMLKEMWordCache)).isOraclePPTOn
  have hrun := hA.on.run_interpret_preprocess_open_of_polyBounded
    (operationEncoding := encFinEnum MLKEMWordOp) (stateEncoding := encMLKEMWordCache)
    (handler := mlkemToFoWordHandler P H hkLen seedLen keyLen)
    (prepare := id) (initial := fun _ => ([], []))
    (resources := fun c w => 8 * w.length + 12 * (P.coinLen c.1 + keyLen c.1) + 14)
    .id' hHandler (.const _) (fun c st => MLKEMWordCachesBounded (P.coinLen c.1 + keyLen c.1) st)
    (fun _ => ⟨by simp, by simp⟩)
    (ComputableInPolyTime.polyBounded (by
      exact (by polytime : ComputableInPolyTime (fun pair : (ℕ × List Bool) × List Bool =>
        8 * pair.2.length + 12 * (P.coinLen pair.1.1 + keyLen pair.1.1) + 14)
        (encProd (encProd encUnary encBits) encBits) encUnary)))
    (fun c request st hst result hresult => by
      obtain ⟨h1, h2, h3⟩ := mlkemToFoWordHandler_support P H hkLen seedLen keyLen c request st
        (Nat.le_add_right _ _) (Nat.le_add_left _ _) hst result hresult
      exact ⟨h1, h2, by lia⟩)
  exact (IsOraclePPTOn.bind_with hrun (by
    change IsOraclePPTOn
      (encProd (encProd encUnary encBits) (encProd encBool encMLKEMWordCache)) encBool
      (fun p => pure p.2.1)
    exact (by polytime : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (Bool × MLKEMWordCache) => p.2.1)
      (encProd (encProd encUnary encBits) (encProd encBool encMLKEMWordCache)) encBool
      ).isOraclePPTOn)).isOraclePPT

/-! #### Section 4B: Saved-Coin Typed Bridge and Asymptotic ML-KEM Theorem -/

section RepresentsBridge

/-- Stateful simulation relation between typed `StateT σ' ProbComp α'` and word-level
`StateT σ ProbComp α` via state projection `rep : σ' → σ` and value encoding `f : α' → α`. -/
@[expose] def MLKEMRepresents {σ σ' α α' : Type} (rep : σ' → σ) (f : α' → α)
    (x' : StateT σ' ProbComp α') (x : StateT σ ProbComp α) : Prop :=
  ∀ s, (ProbComp.eval (x'.run s)).map (fun p => (f p.1, rep p.2)) = ProbComp.eval (x.run (rep s))

/-- Pure monadic lifting preserves `MLKEMRepresents`. -/
theorem MLKEMRepresents.pure {σ σ' α α' : Type} {rep : σ' → σ} {f : α' → α} (a : α') :
    MLKEMRepresents rep f (pure a) (pure (f a)) := by
  intro s; simp [ProbComp.eval_pure]

/-- Monadic bind preserves `MLKEMRepresents`. -/
theorem MLKEMRepresents.bind {σ σ' α α' β β' : Type} {rep : σ' → σ} {f : α' → α}
    {g : β' → β} {x' : StateT σ' ProbComp α'} {x : StateT σ ProbComp α}
    {k' : α' → StateT σ' ProbComp β'} {k : α → StateT σ ProbComp β}
    (hx : MLKEMRepresents rep f x' x) (hk : ∀ a, MLKEMRepresents rep g (k' a) (k (f a))) :
    MLKEMRepresents rep g (x' >>= k') (x >>= k) := by
  intro s
  rw [StateT.run_bind, StateT.run_bind, ProbComp.eval_bind, ProbComp.eval_bind, PMF.map_bind,
    ← hx s, PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun p => hk p.1 p.2)

/-- Post-composition on the typed side preserves `MLKEMRepresents`. -/
theorem MLKEMRepresents.map_left {σ σ' α α' β : Type} {rep : σ' → σ} {f : α' → α}
    {g : β → α'} {x' : StateT σ' ProbComp β} {x : StateT σ ProbComp α}
    (h : MLKEMRepresents rep (fun b => f (g b)) x' x) : MLKEMRepresents rep f (g <$> x') x := by
  intro s
  rw [StateT.run_map, ProbComp.eval_map, PMF.map_comp, ← h s]; rfl

/-- Post-composition on the word side preserves `MLKEMRepresents`. -/
theorem MLKEMRepresents.map_right {σ σ' α α' β : Type} {rep : σ' → σ} {f : α' → α}
    {g : α → β} {x' : StateT σ' ProbComp α'} {x : StateT σ ProbComp α}
    (h : MLKEMRepresents rep f x' x) : MLKEMRepresents rep (fun a => g (f a)) x' (g <$> x) := by
  intro s
  rw [StateT.run_map, ProbComp.eval_map, ← h s, PMF.map_comp]; rfl

/-- Congruence in the output map preserves `MLKEMRepresents`. -/
theorem MLKEMRepresents.congr_fun {σ σ' α α' : Type} {rep : σ' → σ} {f g : α' → α}
    {x' : StateT σ' ProbComp α'} {x : StateT σ ProbComp α}
    (h : MLKEMRepresents rep f x' x) (hfg : ∀ a, f a = g a) : MLKEMRepresents rep g x' x := by
  have : f = g := funext hfg
  exact this ▸ h

/-- Simultaneous post-composition on both sides preserves `MLKEMRepresents`. -/
theorem MLKEMRepresents.map_both {σ σ' α α' β β' : Type} {rep : σ' → σ}
    {f : α' → α} {g' : α' → β'} {g : α → β} {h : β' → β}
    {x' : StateT σ' ProbComp α'} {x : StateT σ ProbComp α}
    (hx : MLKEMRepresents rep f x' x) (heq : ∀ a, h (g' a) = g (f a)) :
    MLKEMRepresents rep h (g' <$> x') (g <$> x) := by
  intro s
  simp only [StateT.run_map, ProbComp.eval_map, PMF.map_comp]
  have := hx s
  rw [← this, PMF.map_comp]
  congr 1; funext p; exact Prod.ext (heq p.1) rfl

private theorem mlkemRepresents_zoomMemoize {σ σ' Key Key' V V' : Type} [BEq Key] [LawfulBEq Key]
    [BEq Key'] [LawfulBEq Key'] (rep : σ' → σ) (get' : σ' → List (Key × V))
    (set' : σ' → List (Key × V) → σ') (get : σ → List (Key' × V'))
    (set : σ → List (Key' × V') → σ) (keyMap : Key ↪ Key') (valueMap : V → V')
    (hget : ∀ s, get (rep s) = (get' s).map fun e => (keyMap e.1, valueMap e.2))
    (hset : ∀ s c, rep (set' s c) = set (rep s) (c.map fun e => (keyMap e.1, valueMap e.2)))
    (d' : ProbComp V) (d : ProbComp V') (hd : (ProbComp.eval d').map valueMap = ProbComp.eval d)
    (key : Key) :
    MLKEMRepresents rep valueMap (RandomOracle.zoomStateT get' set' (memoize (fun _ => d') key))
      (RandomOracle.zoomStateT get set (memoize (fun _ => d) (keyMap key))) := by
  intro s
  change (ProbComp.eval (RandomOracle.zoomStateT get' set' (memoize (fun _ => d') key) s)).map _ =
    ProbComp.eval (RandomOracle.zoomStateT get set (memoize (fun _ => d) (keyMap key)) (rep s))
  rw [RandomOracle.eval_zoomStateT_memoize, RandomOracle.eval_zoomStateT_memoize, PMF.map_comp,
    hget, ← memoize_map (m := PMF) keyMap valueMap (fun _ => ProbComp.eval d')
      (fun _ => ProbComp.eval d) (fun _ => by rw [PMF.monad_map_eq_map, hd]) key (get' s),
    PMF.monad_map_eq_map, PMF.map_comp]
  congr 1; funext ⟨v, c⟩; exact Prod.ext rfl (hset s c)

/-- Simulation lemma for zoomed `memoize` caches using `DecidableEq` instances. -/
theorem mlkemRepresents_zoomMemoize_dec {σ σ' Key Key' V V' : Type}
    [DecidableEq Key] [DecidableEq Key'] (rep : σ' → σ) (get' : σ' → List (Key × V))
    (set' : σ' → List (Key × V) → σ') (get : σ → List (Key' × V'))
    (set : σ → List (Key' × V') → σ) (keyMap : Key ↪ Key') (valueMap : V → V')
    (hget : ∀ s, get (rep s) = (get' s).map fun e => (keyMap e.1, valueMap e.2))
    (hset : ∀ s c, rep (set' s c) = set (rep s) (c.map fun e => (keyMap e.1, valueMap e.2)))
    (d' : ProbComp V) (d : ProbComp V') (hd : (ProbComp.eval d').map valueMap = ProbComp.eval d)
    (key : Key) :
    MLKEMRepresents rep valueMap (RandomOracle.zoomStateT get' set'
      (@memoize Key V ProbComp _ (@instBEqOfDecidableEq Key _) (fun _ => d') key))
      (RandomOracle.zoomStateT get set
        (@memoize Key' V' ProbComp _ (@instBEqOfDecidableEq Key' _) (fun _ => d)
          (keyMap key))) :=
  @mlkemRepresents_zoomMemoize σ σ' Key Key' V V'
    (@instBEqOfDecidableEq Key _) inferInstance
    (@instBEqOfDecidableEq Key' _) inferInstance
    rep get' set' get set keyMap valueMap hget hset d' d hd key

end RepresentsBridge

/-- Canonical embedding `BitString k ↪ List Bool` via `List.ofFn`. -/
@[expose] def mlkemOfFnEmb (k : ℕ) : BitString k ↪ List Bool := ⟨List.ofFn, List.ofFn_injective⟩

/-- Key embedding `(m, h)` for `G` cache entries from typed bitstrings to `List Bool` pairs. -/
@[expose] def mlkemGKeyEmb (mLen hkLen : ℕ) :
    BitString mLen × BitString hkLen ↪ List Bool × List Bool :=
  (mlkemOfFnEmb mLen).prodMap (mlkemOfFnEmb hkLen)

/-- Key embedding `(z, c)` for `J` cache entries from typed types to `List Bool` pairs. -/
@[expose] def mlkemJKeyEmb (P : WordPKE) (zLen n : ℕ) :
    BitString zLen × P.Ciphertext n ↪ List Bool × List Bool :=
  (mlkemOfFnEmb zLen).prodMap (Function.Embedding.subtype _)

/-- Key embedding `(b, m, c)` for `FO-notbot` `H` cache entries. -/
@[expose] def mlkemFoHKeyEmb (P : WordPKE) (n : ℕ) :
    Bool × BitString (P.msgLen n) × P.Ciphertext n ↪ Bool × List Bool × List Bool :=
  (Function.Embedding.refl Bool).prodMap ((mlkemOfFnEmb _).prodMap (Function.Embedding.subtype _))

/-- State projection mapping typed `MLKEMROCache` to word-level `MLKEMWordCache`. -/
@[expose] def mlkemCacheRep (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (st : MLKEMROCache (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n))) :
    MLKEMWordCache :=
  (st.gCache.map fun ⟨k, (v1, v2)⟩ =>
      (mlkemGKeyEmb (P.msgLen n) (hkLen n) k, (List.ofFn v1, List.ofFn v2)),
   st.jCache.map fun ⟨k, v⟩ => (mlkemJKeyEmb P (seedLen n) n k, List.ofFn v))

/-- State projection mapping typed `ROCache` to word-level `ROCache`. -/
@[expose] def foCacheRep (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (st : ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
      (BitString (keyLen n))) :
    ROCache (List Bool) (List Bool) (List Bool) (List Bool) where
  gCache := st.gCache.map fun e => (mlkemOfFnEmb _ e.1, List.ofFn e.2)
  hCache := st.hCache.map fun e => (mlkemFoHKeyEmb P n e.1, List.ofFn e.2)

/-- Single-query word-to-typed translator from `MLKEMWordOp` into typed `MLKEMROResp`. -/
@[expose] noncomputable def mlkemTypedQuery (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) :
    MLKEMWordOp → List Bool →
      OracleComp (MLKEMROResp (M := BitString (P.msgLen n)) (Hk := BitString (hkLen n))
        (Z := BitString (seedLen n)) (CT := P.Ciphertext n) (BitString (P.coinLen n))
        (BitString (keyLen n))) (List Bool)
  | .G, w =>
    if isMLKEMGQuery P hkLen n w then
      let p := mlkemPairDecoder.decode w
      (fun kr : BitString (keyLen n) × BitString (P.coinLen n) =>
        encMLKEMPair (List.ofFn kr.1, List.ofFn kr.2)) <$>
        OracleComp.query (spec := MLKEMROResp (M := BitString (P.msgLen n))
          (Hk := BitString (hkLen n)) (Z := BitString (seedLen n)) (CT := P.Ciphertext n)
          (BitString (P.coinLen n)) (BitString (keyLen n)))
          (MLKEMROQuery.G (BitString.ofList _ p.1, BitString.ofList _ p.2))
    else pure []
  | .J, w =>
    if isMLKEMJQuery P seedLen n w then
      let p := mlkemPairDecoder.decode w
      List.ofFn <$>
        OracleComp.query (spec := MLKEMROResp (M := BitString (P.msgLen n))
          (Hk := BitString (hkLen n)) (Z := BitString (seedLen n)) (CT := P.Ciphertext n)
          (BitString (P.coinLen n)) (BitString (keyLen n)))
          (MLKEMROQuery.J (BitString.ofList _ p.1, P.toCiphertext n p.2))
    else pure []
  | .decaps, w =>
    if w.length ≤ P.ctLen n then
      (fun k => encOption encBits (Option.map List.ofFn k)) <$>
        OracleComp.query (spec := MLKEMROResp (M := BitString (P.msgLen n))
          (Hk := BitString (hkLen n)) (Z := BitString (seedLen n)) (CT := P.Ciphertext n)
          (BitString (P.coinLen n)) (BitString (keyLen n)))
          (MLKEMROQuery.decaps (P.toCiphertext n w))
    else pure []

/-- Typed adversary executing a `MultiTapePTM` with pre-sampled saved coin tape. -/
@[expose] noncomputable def mlkemSavedCoinAdversary (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (c d keyC keyD n : ℕ) :
    MLKEMRandomizedROAdversary (List Bool) (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n)) where
  Coins := List Bool
  coins := BitString.sampleList (savedCoinBudget c d keyC keyD n)
  run tape := fun ⟨pk, ct, key⟩ =>
    if (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)).length ≤ keyC * (n + 1) ^ keyD then
      Decoder.bool.decode <$> machine.runCoins (mlkemTypedQuery P hkLen seedLen keyLen n)
        (tape.take (c * ((encProd encUnary encBits
          (n, Encryption.encKEMChallenge (pk, List.ofFn key, ct.val))).length + 1) ^ d))
        (encProd encUnary encBits (n, Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)))
    else pure false

private theorem isQueryBounded_mlkemTypedQuery (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    (n : ℕ) (op : MLKEMWordOp) (w : List Bool) :
    OracleComp.IsQueryBounded (mlkemTypedQuery P hkLen seedLen keyLen n op w) 1 := by
  cases op <;> simp only [mlkemTypedQuery] <;> split
  all_goals
    first
    | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    | exact .pure _ _

/-- Query-budget bound for `mlkemSavedCoinAdversary` against `savedCoinBudget`. -/
theorem mlkemSavedCoinAdversary_queryBounds (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (c d keyC keyD n : ℕ) :
    (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).QueryBounds
      (savedCoinBudget c d keyC keyD n) (savedCoinBudget c d keyC keyD n) := by
  intro ω ch
  have htotal : OracleComp.IsQueryBounded
      ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run ω ch)
      (savedCoinBudget c d keyC keyD n) := by
    obtain ⟨pk, ct, key⟩ := ch
    simp only [mlkemSavedCoinAdversary]
    split
    · rename_i hlen
      apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
      apply (_root_.Turing.MultiTapePTM.isCostBounded_runCoins machine
        (mlkemTypedQuery P hkLen seedLen keyLen n) 1
        (isQueryBounded_mlkemTypedQuery P hkLen seedLen keyLen n) _ _).mono
      simp only [Nat.mul_one]
      exact (List.length_take_le _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hlen)
    · exact .pure _ _
  exact ⟨htotal.of_le fun q => by cases q <;> simp, htotal.of_le fun q => by cases q <;> simp⟩

/-- Distribution of encoded `(pk, k, c)` challenge words generated by `P`. -/
@[expose] noncomputable def mlkemChallengeWords (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) :
    ProbComp (List Bool × Unit) := do
  let pk ← Prod.fst <$> P.keyGen n
  let m ← BitString.sampleList (P.msgLen n)
  let c ← P.encrypt n pk m
  let k ← BitString.sampleList (keyLen n)
  return (Encryption.encKEMChallenge (pk, k, c), ())

private theorem isPPTOn_mlkemChallengeWords {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encUnit) (mlkemChallengeWords P keyLen) := by
  have hc : IsPPTOn (encProd encUnary encBits) encBits (fun x : ℕ × List Bool => do
      let m ← BitString.sampleList (P.msgLen x.1)
      P.encrypt x.1 x.2 m) :=
    (hP.msgLen.comp (ComputableInPolyTime.fst _ _)).sampleList.bind_with
      (hP.isPPTOn_encrypt.preprocess
        (prepare := fun y : (ℕ × List Bool) × List Bool => (y.1.1, y.1.2, y.2)) (by fun_prop))
  have hk : IsPPTOn (encProd (encProd encUnary encBits) encBits) (encProd encBits encUnit)
      (fun y : (ℕ × List Bool) × List Bool =>
        (fun k => (Encryption.encKEMChallenge (y.1.2, k, y.2), ())) <$>
          BitString.sampleList (keyLen y.1.1)) :=
    (hkeyLen.comp (by fun_prop)).sampleList.map_with
      ((ComputableInPolyTime.encoding_comp (by fun_prop)).prod (by fun_prop))
  refine ((hP.keyGen.map (ComputableInPolyTime.fst _ _)).bind_with (second := fun n pk =>
      (do let m ← BitString.sampleList (P.msgLen n); P.encrypt n pk m) >>= fun c =>
        (fun k => (Encryption.encKEMChallenge (pk, k, c), ())) <$> BitString.sampleList (keyLen n))
    (hc.bind_with hk)).congr fun n => ?_
  simp only [mlkemChallengeWords, bind_assoc, bind_pure_comp]

/-- Support membership of honestly encrypted challenge words in `mlkemChallengeWords`. -/
theorem mem_support_mlkemChallengeWords (P : WordPKE) (keyLen : ℕ → ℕ)
    {n : ℕ} {pk sk : List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (P.keyGen n)).support) (m : BitString (P.msgLen n))
    (r : BitString (P.coinLen n)) (k : BitString (keyLen n)) :
    (Encryption.encKEMChallenge (pk, List.ofFn k, P.encDet n pk (List.ofFn m) (List.ofFn r)),
      ()) ∈ (ProbComp.eval (mlkemChallengeWords P keyLen n)).support := by
  simp only [mlkemChallengeWords, WordPKE.encrypt, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.support_bind, PMF.support_map, PMF.support_pure, Set.mem_iUnion,
    Set.mem_image, Set.mem_singleton_iff, BitString.eval_sampleList,
    BitString.mem_support_uniformList_iff, exists_prop, exists_exists_and_eq_and]
  exact ⟨(pk, sk), hkeys, List.ofFn m, by simp, P.encDet n pk (List.ofFn m) (List.ofFn r),
    ⟨List.ofFn r, by simp, rfl⟩, List.ofFn k, by simp, rfl⟩

/-- Saved-coin replay property relating word-level `A` and `MultiTapePTM` `machine` on
arbitrary `MLKEMRepresents`-related handlers. -/
@[expose] def MLKEMReplays (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ) : Prop :=
  ∀ (pk : List Bool) (ct : P.Ciphertext n) (key : BitString (keyLen n)),
    (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val), ()) ∈
      (ProbComp.eval (mlkemChallengeWords P keyLen n)).support →
    ∀ {σ σ' : Type} (rep : σ' → σ)
      (handler' : (q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
        (BitString (seedLen n)) (P.Ciphertext n)) →
        StateT σ' ProbComp (MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q))
      (handler : MLKEMWordOp × List Bool → StateT σ ProbComp (List Bool)),
      (∀ op w, MLKEMRepresents rep id
        (OracleComp.interpret handler' (mlkemTypedQuery P hkLen seedLen keyLen n op w))
        (handler (op, w))) →
      ∀ s : σ',
        ProbOracleComp.runWith (fun q st => ProbComp.eval (handler q st))
            (A n (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val))) (rep s) =
          (ProbComp.eval (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine
              c d keyC keyD n).coins).bind
            fun ω => (ProbComp.eval ((OracleComp.interpret handler'
              ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run
                ω ⟨pk, ct, key⟩)).run s)).map fun p => (p.1, rep p.2)

private theorem run_runCoins_mlkemTypedQuery {P : WordPKE} {hkLen seedLen keyLen : ℕ → ℕ}
    {σ σ' : Type} (n : ℕ) (rep : σ' → σ)
    (handler' : (q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
      (BitString (seedLen n)) (P.Ciphertext n)) →
      StateT σ' ProbComp (MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q))
    (handler : MLKEMWordOp × List Bool → StateT σ ProbComp (List Bool))
    (hstep : ∀ op w, MLKEMRepresents rep id
      (OracleComp.interpret handler' (mlkemTypedQuery P hkLen seedLen keyLen n op w))
      (handler (op, w)))
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (tape input : List Bool) (s : σ') :
    (ProbComp.eval ((OracleComp.interpret handler'
        (machine.runCoins (mlkemTypedQuery P hkLen seedLen keyLen n) tape input)).run s)).map
        (fun p => (p.1, rep p.2)) =
      ProbOracleComp.runWith (fun q st => ProbComp.eval (handler q st))
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input) (rep s) := by
  let W := machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : MLKEMWordOp × List Bool => List Bool) (op, w))
    tape input
  have h₁ : machine.runCoins (mlkemTypedQuery P hkLen seedLen keyLen n) tape input =
      OracleComp.interpret (fun q => mlkemTypedQuery P hkLen seedLen keyLen n q.1 q.2) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have h₂ : machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input =
      OracleComp.interpret (fun q => ProbOracleComp.query q) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  rw [h₁, h₂, OracleComp.interpret_interpret,
    OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
    ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]
  exact OracleComp.run_interpret_map_state _ _ rep (fun q st => hstep q.1 q.2 st) W s

/-- Saved-coin extraction theorem for uniform strict oracle PPT `MLKEMWordOp` adversaries. -/
theorem exists_mlkemSavedCoins {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkLen seedLen : ℕ → ℕ)
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ),
      ∀ n, MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD := by
  obtain ⟨k, Control, hfinite, machine, c, d, keyC, keyD, hkeys, -, -, hrun⟩ :=
    hA.exists_savedCoins_of_keyGen (isPPTOn_mlkemChallengeWords hP hkeyLen)
  refine ⟨k, Control, hfinite, machine, c, d, keyC, keyD, ?_⟩
  intro n pk ct key hmem σ σ' rep handler' handler hstep s
  have hlen : (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)).length ≤
      keyC * (n + 1) ^ keyD := hkeys n _ hmem
  have hdecode (x : PMF (Bool × σ)) :
      (x.map (Prod.map encBool id)).map (Prod.map Decoder.bool.decode id) = x := by
    rw [PMF.map_comp]; convert PMF.map_id x; funext p
    exact Prod.ext (Decoder.bool.decode_enc _) rfl
  rw [← hdecode (ProbOracleComp.runWith _ _ _), ← ProbOracleComp.runWith_map, hrun n _ hlen,
    PMF.map_bind]
  simp only [mlkemSavedCoinAdversary, BitString.eval_sampleList]
  congr 1; funext ω; simp only [hlen, ↓reduceIte]
  rw [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map, PMF.map_comp,
    ← run_runCoins_mlkemTypedQuery n rep handler' handler hstep, PMF.map_comp]
  rfl

/-- Equivalence between `BitString.uniformList k` and `List.ofFn <$> uniform (BitString k)`. -/
theorem uniformList_eq_map_ofFn (k : ℕ) :
    BitString.uniformList k = (ProbComp.eval (ProbComp.uniform (BitString k))).map List.ofFn := by
  rw [ProbComp.eval_uniform]; rfl

/-- Simulation between typed `G` cache memoization and word-level `G` cache memoization. -/
theorem represents_mlkemWordRO_G (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (m : BitString (P.msgLen n)) (h : BitString (hkLen n)) :
    MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n)
      (fun kr : BitString (keyLen n) × BitString (P.coinLen n) =>
        (List.ofFn kr.1, List.ofFn kr.2))
      (fun st => do
        let (kr, g') ← (Cslib.memoize (fun _ => Prod.mk <$>
          ProbComp.uniform (BitString (keyLen n)) <*>
            ProbComp.uniform (BitString (P.coinLen n))) (m, h)).run st.gCache
        return (kr, { st with gCache := g' }))
      (fun st => do
        let (kr, g') ← memoize (fun _ => do
          let k ← BitString.sampleList (keyLen n)
          let r ← BitString.sampleList (P.coinLen n)
          pure (k, r)) (mlkemGKeyEmb (P.msgLen n) (hkLen n) (m, h)) st.1
        return (kr, (g', st.2))) := by
  have hd : (ProbComp.eval (Prod.mk <$> ProbComp.uniform (BitString (keyLen n)) <*>
      ProbComp.uniform (BitString (P.coinLen n)))).map
      (fun kr => (List.ofFn kr.1, List.ofFn kr.2)) =
      ProbComp.eval (do
        let k ← BitString.sampleList (keyLen n)
        let r ← BitString.sampleList (P.coinLen n)
        pure (k, r)) := by
    simp only [Seq.seq, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      BitString.eval_sampleList, uniformList_eq_map_ofFn, _root_.PMF.map, _root_.PMF.bind_bind,
      _root_.PMF.pure_bind, Function.comp_def]
  change MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n)
    (fun kr : BitString (keyLen n) × BitString (P.coinLen n) =>
      (List.ofFn kr.1, List.ofFn kr.2))
    (RandomOracle.zoomStateT MLKEMROCache.gCache (fun st c => { st with gCache := c })
      (memoize (fun _ => Prod.mk <$> ProbComp.uniform (BitString (keyLen n)) <*>
        ProbComp.uniform (BitString (P.coinLen n))) (m, h)))
    (RandomOracle.zoomStateT Prod.fst (fun st c => (c, st.2))
      (memoize (fun _ => do
        let k ← BitString.sampleList (keyLen n)
        let r ← BitString.sampleList (P.coinLen n)
        pure (k, r)) (mlkemGKeyEmb (P.msgLen n) (hkLen n) (m, h))))
  exact mlkemRepresents_zoomMemoize (mlkemCacheRep P hkLen seedLen keyLen n)
    MLKEMROCache.gCache (fun st c => { st with gCache := c }) Prod.fst (fun st c => (c, st.2))
    (mlkemGKeyEmb (P.msgLen n) (hkLen n))
    (fun kr => (List.ofFn kr.1, List.ofFn kr.2))
    (fun _ => rfl) (fun _ _ => rfl) _ _ hd (m, h)

/-- Simulation between typed `J` cache memoization and word-level `J` cache memoization. -/
theorem represents_mlkemWordRO_J (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (z : BitString (seedLen n)) (c : P.Ciphertext n) :
    MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n) List.ofFn
      (fun st => do
        let (k, j') ← (Cslib.memoize (fun _ => ProbComp.uniform (BitString (keyLen n)))
          (z, c)).run st.jCache
        return (k, { st with jCache := j' }))
      (fun st => do
        let (k, j') ← memoize (fun _ => BitString.sampleList (keyLen n))
          (mlkemJKeyEmb P (seedLen n) n (z, c)) st.2
        return (k, (st.1, j'))) := by
  change MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n) List.ofFn
    (RandomOracle.zoomStateT MLKEMROCache.jCache (fun st c' => { st with jCache := c' })
      (memoize (fun _ => ProbComp.uniform (BitString (keyLen n))) (z, c)))
    (RandomOracle.zoomStateT Prod.snd (fun st c' => (st.1, c'))
      (memoize (fun _ => BitString.sampleList (keyLen n))
        (mlkemJKeyEmb P (seedLen n) n (z, c))))
  exact mlkemRepresents_zoomMemoize (mlkemCacheRep P hkLen seedLen keyLen n)
    MLKEMROCache.jCache (fun st c' => { st with jCache := c' }) Prod.snd (fun st c' => (st.1, c'))
    (mlkemJKeyEmb P (seedLen n) n) List.ofFn
    (fun _ => rfl) (fun _ _ => rfl) (ProbComp.uniform (BitString (keyLen n)))
    (BitString.sampleList (keyLen n)) (by rw [BitString.eval_sampleList, uniformList_eq_map_ofFn])
    (z, c)

private theorem mlkemWordRO_G (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    mlkemWordRO P hkLen seedLen keyLen n (.G, w) =
      if isMLKEMGQuery P hkLen n w then (fun st => do
        let (kr, g') ← memoize (fun _ => do
          let k ← BitString.sampleList (keyLen n)
          let r ← BitString.sampleList (P.coinLen n)
          pure (k, r)) (mlkemPairDecoder.decode w) st.1
        return (encMLKEMPair kr, (g', st.2)))
      else fun st => pure ([], st) := by
  funext st; by_cases h : isMLKEMGQuery P hkLen n w = true <;> simp [mlkemWordRO, h]

private theorem mlkemWordRO_J (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    mlkemWordRO P hkLen seedLen keyLen n (.J, w) =
      if isMLKEMJQuery P seedLen n w then (fun st => do
        let (k, j') ← memoize (fun _ => BitString.sampleList (keyLen n))
          (mlkemPairDecoder.decode w) st.2
        return (k, (st.1, j')))
      else fun st => pure ([], st) := by
  funext st; by_cases h : isMLKEMJQuery P seedLen n w = true <;> simp [mlkemWordRO, h]

private theorem represents_mlkemRo_G (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (m : BitString (P.msgLen n)) (h : BitString (hkLen n)) :
    MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n)
      (fun kr => encMLKEMPair (List.ofFn kr.1, List.ofFn kr.2))
      (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n))) dk' cStar
        (MLKEMROQuery.G (m, h)))
      (mlkemWordRO P hkLen seedLen keyLen n (.G, encMLKEMPair (List.ofFn m, List.ofFn h))) := by
  have hq : isMLKEMGQuery P hkLen n (encMLKEMPair (List.ofFn m, List.ofFn h)) = true := by
    unfold isMLKEMGQuery; rw [mlkemPairDecoder.decode_enc]; simp [List.length_ofFn]
  intro s
  simp only [mlkemRoHandler, mlkemWordRO_G, hq, ↓reduceIte, mlkemPairDecoder.decode_enc]
  have hG_rep := represents_mlkemWordRO_G P hkLen seedLen keyLen n m h s
  dsimp only [MLKEMRepresents, StateT.run, WordPKE.finitePKE] at hG_rep ⊢
  simp only [mlkemGKeyEmb, mlkemOfFnEmb, Function.Embedding.prodMap, Prod.map,
    Function.Embedding.coeFn_mk] at hG_rep
  have hG2 := congrArg (_root_.PMF.map (Prod.map encMLKEMPair id)) hG_rep
  rw [_root_.PMF.map_comp] at hG2
  dsimp only [Function.comp_def, Prod.map, id_eq] at hG2
  rw [hG2]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.map, _root_.PMF.bind_bind,
    _root_.PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq]

private theorem represents_mlkemRo_J (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (z' : BitString (seedLen n)) (c : P.Ciphertext n) :
    MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n) List.ofFn
      (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n))) dk' cStar
        (MLKEMROQuery.J (z', c)))
      (mlkemWordRO P hkLen seedLen keyLen n (.J, encMLKEMPair (List.ofFn z', c.val))) := by
  have hq : isMLKEMJQuery P seedLen n (encMLKEMPair (List.ofFn z', c.val)) = true := by
    unfold isMLKEMJQuery; rw [mlkemPairDecoder.decode_enc]; simp [List.length_ofFn, c.property]
  intro s
  simp only [mlkemRoHandler, mlkemWordRO_J, hq, ↓reduceIte, mlkemPairDecoder.decode_enc]
  have hJ_rep := represents_mlkemWordRO_J P hkLen seedLen keyLen n z' c s
  dsimp only [MLKEMRepresents, StateT.run] at hJ_rep ⊢
  simp only [mlkemJKeyEmb, mlkemOfFnEmb, Function.Embedding.prodMap, Prod.map,
    Function.Embedding.coeFn_mk, Function.Embedding.subtype] at hJ_rep
  have hbeq : (@Subtype.instBEq (List Bool) (fun w => w.length ≤ P.ctLen n) inferInstance) =
      (@instBEqOfDecidableEq (P.Ciphertext n) inferInstance) := by
    change ({ beq := fun a b => a.val == b.val } : BEq (P.Ciphertext n)) =
      { beq := fun a b => decide (a = b) }
    congr; funext a b; exact Bool.eq_iff_iff.mpr (by simp [Subtype.ext_iff])
  rw [← hbeq]
  exact hJ_rep

private theorem represents_mlkemRo_J_wrap (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (w : List Bool) (hw : w.length ≤ P.ctLen n) :
    MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n)
      (fun o => encOption encBits (Option.map List.ofFn o))
      (some <$> mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
        dk' cStar (.J (dk'.seed, P.toCiphertext n w)))
      (encOption encBits <$> ((some ∘ List.take (keyLen n)) <$>
        mlkemWordRO P hkLen seedLen keyLen n (.J, encMLKEMPair (List.ofFn dk'.seed, w)))) := by
  intro s
  have hJ' := represents_mlkemRo_J P hkLen seedLen keyLen n dk' cStar
    dk'.seed (P.toCiphertext n w) s
  rw [WordPKE.toCiphertext_val hw] at hJ'
  simp only [StateT.run_map, ProbComp.eval_map, PMF.map_comp]
  rw [← hJ', PMF.map_comp]
  congr 1; funext ⟨k, st'⟩
  simp [encOption_some, List.take_of_length_le (show (List.ofFn k).length ≤ keyLen n by simp)]

private theorem represents_mlkemCcaWordOracle_decaps_some (P : WordPKE)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (pk sk : List Bool)
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (pkHash : BitString (hkLen n)) (z : BitString (seedLen n)) (cStar : P.Ciphertext n)
    (w : List Bool) (hw : w.length ≤ P.ctLen n) (m : BitString (P.msgLen n)) :
    let dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
        (BitString (seedLen n)) := { sk := sk, pk := pk, pkHash := pkHash, seed := z }
    let ro := mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n))) dk' cStar
    MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n)
      (fun o => encOption encBits (Option.map List.ofFn o))
      (do
        let derived ← ro (.G (m, pkHash))
        if (P.finitePKE n).encDet pk m derived.2 = P.toCiphertext n w then
          return some derived.1
        else
          some <$> ro (.J (z, P.toCiphertext n w)))
      (encOption encBits <$> (do
        let w_1 ← mlkemWordRO P hkLen seedLen keyLen n
          (.G, encMLKEMPair (List.ofFn m, List.ofFn pkHash))
        let (k', r') := mlkemPairDecoder.decode w_1
        if P.encDet n pk (List.ofFn m) (r'.take (P.coinLen n)) = w then
          return some (k'.take (keyLen n))
        else
          (some ∘ List.take (keyLen n)) <$>
            mlkemWordRO P hkLen seedLen keyLen n (.J, encMLKEMPair (List.ofFn z, w)))) := by
  intro dk' ro s
  have hGs := represents_mlkemRo_G P hkLen seedLen keyLen n dk' cStar m pkHash s
  have hJ_wrap := represents_mlkemRo_J_wrap P hkLen seedLen keyLen n dk' cStar w hw
  dsimp only [MLKEMRepresents, dk'] at hGs ⊢
  simp only [StateT.run_map, StateT.run_bind, ProbComp.eval_map, ProbComp.eval_bind,
    _root_.PMF.map_bind] at hGs ⊢
  let F (p : List Bool × MLKEMWordCache) : PMF (List Bool × MLKEMWordCache) :=
    ((let (k', r') := mlkemPairDecoder.decode p.1
      if P.encDet n pk (List.ofFn m) (List.take (P.coinLen n) r') = w then
        (pure (encOption encBits (some (List.take (keyLen n) k'))) :
          StateT MLKEMWordCache ProbComp (List Bool))
      else
        encOption encBits <$> ((some ∘ List.take (keyLen n)) <$>
          mlkemWordRO P hkLen seedLen keyLen n (.J, encMLKEMPair (List.ofFn z, w)))) p.2).eval
  have hL :
      ((ProbComp.eval ((ro (.G (m, pkHash))).run s)).bind
        fun x => _root_.PMF.map (fun p => (encOption encBits (Option.map List.ofFn p.1),
          mlkemCacheRep P hkLen seedLen keyLen n p.2))
          (ProbComp.eval ((if (P.finitePKE n).encDet pk m x.1.2 = P.toCiphertext n w then
              pure (some x.1.1)
            else
              some <$> ro (.J (z, P.toCiphertext n w))) x.2))) =
      (_root_.PMF.map (fun p => (encMLKEMPair (List.ofFn p.1.1, List.ofFn p.1.2),
          mlkemCacheRep P hkLen seedLen keyLen n p.2))
        (ProbComp.eval ((ro (.G (m, pkHash))).run s))).bind F := by
    rw [_root_.PMF.bind_map]
    refine congrArg _ (funext fun ⟨kr, st'⟩ => ?_)
    dsimp only [F, Function.comp_def]
    simp only [mlkemPairDecoder.decode_enc,
      List.take_of_length_le (show (List.ofFn kr.2).length ≤ P.coinLen n by simp)]
    have hiff := WordPKE.toCiphertext_inj (P := P) (hfit _ _ (List.length_ofFn (f := m))
      (List.length_ofFn (f := kr.2))) hw
    have hfe : (P.finitePKE n).encDet pk m kr.2 = P.toCiphertext n w ↔
        P.encDet n pk (List.ofFn m) (List.ofFn kr.2) = w := by
      change P.toCiphertext n (P.encDet n pk (List.ofFn m) (List.ofFn kr.2)) =
        P.toCiphertext n w ↔ _; exact hiff
    split_ifs with h1 h2 h2
    · simp only [List.take_of_length_le (show (List.ofFn kr.1).length ≤ keyLen n by simp),
        encOption_some]
      rw [show ((pure (some kr.1) : StateT _ ProbComp _) st').eval =
          _root_.PMF.pure (some kr.1, st') from ProbComp.eval_pure _,
        show ((pure (true :: encBits (List.ofFn kr.1)) : StateT MLKEMWordCache ProbComp _)
          (mlkemCacheRep P hkLen seedLen keyLen n st')).eval =
          _root_.PMF.pure (true :: encBits (List.ofFn kr.1),
            mlkemCacheRep P hkLen seedLen keyLen n st') from ProbComp.eval_pure _]
      simp only [_root_.PMF.map, _root_.PMF.pure_bind, Function.comp_def, Option.map_some,
        encOption_some]
    · exact absurd (hfe.mp h1) h2
    · exact absurd (hfe.mpr h2) h1
    · have hw' := hJ_wrap st'
      dsimp only [ro, mlkemRoHandler, Functor.map, StateT.map, StateT.run, dk'] at hw' ⊢
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.map_bind,
        _root_.PMF.bind_bind, _root_.PMF.pure_bind, Function.comp_def] at hw' ⊢
      exact hw'
  dsimp only [ro, mlkemRoHandler, StateT.run] at hL hGs ⊢
  rw [hL, hGs]
  refine congrArg _ (funext fun ⟨w', st''⟩ => ?_)
  dsimp only [F, Function.comp_def]
  split_ifs
  · rw [show ((pure ((encOption encBits) (some (List.take (keyLen n)
        (mlkemPairDecoder.decode w').1))) : StateT MLKEMWordCache ProbComp _) st'').eval =
        _root_.PMF.pure _ from ProbComp.eval_pure _,
      show ((pure (some (List.take (keyLen n)
        (mlkemPairDecoder.decode w').1)) : StateT MLKEMWordCache ProbComp _) st'').eval =
        _root_.PMF.pure _ from ProbComp.eval_pure _]
    simp only [_root_.PMF.map, _root_.PMF.pure_bind, Function.comp_def]
  · simp only [Functor.map, StateT.map, ProbComp.eval_bind, ProbComp.eval_pure,
      _root_.PMF.map, _root_.PMF.bind_bind, _root_.PMF.pure_bind, encOption_some,
      Function.comp_def]

private theorem represents_mlkemCcaWordOracle (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    (n : ℕ) (pk sk : List Bool) (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (pkHash : BitString (hkLen n)) (z : BitString (seedLen n)) (cStar : P.Ciphertext n)
    (op : MLKEMWordOp) (w : List Bool) :
    MLKEMRepresents (mlkemCacheRep P hkLen seedLen keyLen n) id
      (OracleComp.interpret
        (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
          { sk := sk, pk := pk, pkHash := pkHash, seed := z } cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n op w))
      (mlkemCcaWordOracle P hkLen seedLen keyLen n
        { sk := sk, pk := pk, pkHash := List.ofFn pkHash, seed := List.ofFn z }
        cStar.val (op, w)) := by
  let dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)) := { sk := sk, pk := pk, pkHash := pkHash, seed := z }
  cases op with
  | G =>
    simp only [mlkemTypedQuery, mlkemCcaWordOracle]
    split_ifs with hq
    · have hy := hq; unfold isMLKEMGQuery at hy
      rcases hd : mlkemPairDecoder.decode w with ⟨m, h⟩; rw [hd] at hy
      simp only [Bool.and_eq_true, beq_iff_eq] at hy; obtain ⟨⟨hweq, hm⟩, hh⟩ := hy
      simp only [OracleComp.interpret_map, OracleComp.interpret_query]
      refine MLKEMRepresents.map_left ?_
      have hw' : encMLKEMPair (List.ofFn (BitString.ofList (P.msgLen n) m),
          List.ofFn (BitString.ofList (hkLen n) h)) = w := by
        rw [BitString.ofFn_ofList hm, BitString.ofFn_ofList hh, hweq]
      rw [← hw']
      exact (represents_mlkemRo_G P hkLen seedLen keyLen n dk' cStar
        (BitString.ofList _ m) (BitString.ofList _ h)).congr_fun fun _ => rfl
    · simp only [OracleComp.interpret_pure, mlkemWordRO_G, hq, Bool.false_eq_true, ↓reduceIte]
      exact MLKEMRepresents.pure (f := id) []
  | J =>
    simp only [mlkemTypedQuery, mlkemCcaWordOracle]
    split_ifs with hq
    · have hy := hq; unfold isMLKEMJQuery at hy
      rcases hd : mlkemPairDecoder.decode w with ⟨z', c⟩; rw [hd] at hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy
      obtain ⟨⟨hweq, hz⟩, hc⟩ := hy
      simp only [OracleComp.interpret_map, OracleComp.interpret_query]
      refine MLKEMRepresents.map_left ?_
      have hw' : encMLKEMPair (List.ofFn (BitString.ofList (seedLen n) z'),
          (P.toCiphertext n c).val) = w := by
        rw [BitString.ofFn_ofList hz, WordPKE.toCiphertext_val hc, hweq]
      rw [← hw']
      exact (represents_mlkemRo_J P hkLen seedLen keyLen n dk' cStar
        (BitString.ofList _ z') (P.toCiphertext n c)).congr_fun fun _ => rfl
    · simp only [OracleComp.interpret_pure, mlkemWordRO_J, hq, Bool.false_eq_true, ↓reduceIte]
      exact MLKEMRepresents.pure (f := id) []
  | decaps =>
    simp only [mlkemTypedQuery, mlkemCcaWordOracle]
    by_cases hw : w.length ≤ P.ctLen n
    · simp only [hw, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query]
      refine MLKEMRepresents.map_left ?_
      by_cases hc : w = cStar.val
      · have hc' : P.toCiphertext n w = cStar :=
          Subtype.ext (by rw [WordPKE.toCiphertext_val hw, hc])
        intro s; simp only [mlkemRoHandler, hc', ↓reduceIte]
        simp only [hc, ↓reduceIte, StateT.run_pure, ProbComp.eval_pure, _root_.PMF.map,
          _root_.PMF.pure_bind, Function.comp_def]; rfl
      · have hc' : P.toCiphertext n w ≠ cStar := fun h => hc (by
          rw [← h, WordPKE.toCiphertext_val hw])
        simp only [mlkemRoHandler, hc', ↓reduceIte, hc, mlkemDecapsM, withMLKEMRO,
          mlkemDecapsWord, hw]
        have hdec : (P.finitePKE n).dec sk (P.toCiphertext n w) =
            (P.dec n sk w).bind fun m =>
              if m.length = P.msgLen n then some (BitString.ofList _ m) else none := by
          simp only [WordPKE.finitePKE, WordPKE.toCiphertext_val hw]
        have hdec' : (P.toExplicitCoin n).dec sk w =
            (P.dec n sk w).filter fun m => m.length == P.msgLen n := rfl
        have hJ_wrap := represents_mlkemRo_J_wrap P hkLen seedLen keyLen n dk' cStar w hw
        simp only [hdec, hdec']
        cases hD : P.dec n sk w with
        | none =>
          simp only [Option.bind_none, Option.filter_none, OracleComp.interpret_map,
            OracleComp.interpret_query, ProbOracleComp.interpret_query]
          exact hJ_wrap
        | some m =>
          by_cases hm : m.length = P.msgLen n
          · obtain ⟨m, rfl⟩ : ∃ m', m = List.ofFn m' := ⟨_, (BitString.ofFn_ofList hm).symm⟩
            simp only [Option.bind_some, Option.filter_some, List.length_ofFn, ↓reduceIte,
              BitString.ofList_ofFn, beq_self_eq_true, OracleComp.interpret_bind,
              OracleComp.interpret_query, ProbOracleComp.interpret_query]
            simpa only [apply_ite (OracleComp.interpret _), OracleComp.interpret_pure,
              OracleComp.interpret_map, OracleComp.interpret_query, ProbOracleComp.interpret_query,
              mlkemRoHandler, id_eq] using represents_mlkemCcaWordOracle_decaps_some P hkLen seedLen
              keyLen n pk sk hfit pkHash z cStar w hw m
          · have hm' : (m.length == P.msgLen n) = false := by simpa using hm
            simp only [Option.bind_some, Option.filter_some, hm, hm', ↓reduceIte,
              Bool.false_eq_true, OracleComp.interpret_map, OracleComp.interpret_query,
              ProbOracleComp.interpret_query]
            exact hJ_wrap
    · have hc : w ≠ cStar.val := fun h => hw (h ▸ cStar.property)
      simp only [hw, hc, ↓reduceIte, OracleComp.interpret_pure, withMLKEMRO, mlkemDecapsWord,
        map_pure, encOption_none]
      exact MLKEMRepresents.pure (f := id) []

private theorem eval_withMLKEMRO_encaps (P : WordPKE) {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n) (n : ℕ)
    (pk : List Bool) :
    ProbComp.eval ((withMLKEMRO P hkLen seedLen keyLen n
      (mlkemEncapsWord P H keyLen n pk)).run ([], [])) =
      (ProbComp.eval (ProbComp.uniform (BitString (P.msgLen n)))).bind fun mStar =>
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kReal =>
      (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).bind fun rStar =>
        PMF.pure ((P.encDet n pk (List.ofFn mStar) (List.ofFn rStar), List.ofFn kReal),
          mlkemCacheRep P hkLen seedLen keyLen n
            { gCache := [((mStar, BitString.ofList (hkLen n) (H n pk)), (kReal, rStar))],
              jCache := [] }) := by
  let H_typed (pk : List Bool) : BitString (hkLen n) := BitString.ofList _ (H n pk)
  have hHpk : List.ofFn (H_typed pk) = H n pk := BitString.ofFn_ofList (hHlen n pk)
  rw [withMLKEMRO, ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [mlkemEncapsWord, ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
    uniformList_eq_map_ofFn, PMF.bind_map]
  congr 1 with mStar : 1
  dsimp only [Function.comp_def]
  have hGword : isMLKEMGQuery P hkLen n (encMLKEMPair (List.ofFn mStar, H n pk)) = true := by
    unfold isMLKEMGQuery; rw [mlkemPairDecoder.decode_enc]; simp [List.length_ofFn, hHlen n pk]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, mlkemWordRO, hGword, ↓reduceIte, mlkemPairDecoder.decode_enc,
    memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    uniformList_eq_map_ofFn, PMF.bind_map, _root_.PMF.bind_bind, _root_.PMF.pure_bind,
    Function.comp_def]
  congr 1 with kReal : 1; congr 1 with rStar : 1
  rw [List.take_of_length_le (show (List.ofFn rStar).length ≤ P.coinLen n by simp),
    List.take_of_length_le (show (List.ofFn kReal).length ≤ keyLen n by simp)]
  simp only [mlkemCacheRep, mlkemGKeyEmb, mlkemOfFnEmb, List.map_cons, List.map_nil,
    Function.Embedding.prodMap, Prod.map, Function.Embedding.coeFn_mk,
    BitString.ofFn_ofList (hHlen n pk)]

/-- Distributional equality between `mlkemRomIndCcaGameWord` and `mlkemRoIndCcaGame` under the
saved-coin adversary `mlkemSavedCoinAdversary`. -/
theorem eval_mlkemRomIndCcaGameWord_eq {P : WordPKE} {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} (hfit : P.CiphertextFits)
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) {n : ℕ}
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A b n) =
      ProbComp.eval ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).play
        (mlkemRoIndCcaGame (P.finitePKE n) (ProbComp.uniform (BitString (P.msgLen n)))
          (ProbComp.uniform (BitString (seedLen n))) (ProbComp.uniform (BitString (keyLen n)))
          (fun pk => BitString.ofList (hkLen n) (H n pk))) b) := by
  let H_typed (pk : List Bool) : BitString (hkLen n) := BitString.ofList (hkLen n) (H n pk)
  simp only [mlkemRomIndCcaGameWord, mlkemKeyGenWord, MLKEMRandomizedROAdversary.play,
    mlkemRoIndCcaGame, MLKEMTransform.keyGenWith, WordPKE.finitePKE, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, uniformList_eq_map_ofFn, pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine
    c d keyC keyD n).coins)]
  apply PMF.bind_congr_on_support
  rintro ⟨pk, sk⟩ hkeys
  have hfit' := hfit n pk sk hkeys
  have hHpk : List.ofFn (H_typed pk) = H n pk := BitString.ofFn_ofList (hHlen n pk)
  simp only [eval_withMLKEMRO_encaps P hHlen n pk, ProbOracleComp.eval_run_interpret_eq_runWith,
    pmf_norm]
  have hrun (z : BitString (seedLen n)) (mStar : BitString (P.msgLen n))
      (kReal : BitString (keyLen n)) (rStar : BitString (P.coinLen n))
      (kRand : BitString (keyLen n)) :
      (ProbOracleComp.runWith (fun q st => ProbComp.eval
          (mlkemCcaWordOracle P hkLen seedLen keyLen n
            { sk := sk, pk := pk, pkHash := H n pk, seed := List.ofFn z }
            (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar)) q st))
        (A n (Encryption.encKEMChallenge (pk, if b = true then List.ofFn kRand else List.ofFn kReal,
          P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))))
        (mlkemCacheRep P hkLen seedLen keyLen n
          { gCache := [((mStar, BitString.ofList (hkLen n) (H n pk)), (kReal, rStar))],
            jCache := [] })).bind
        (fun p => _root_.PMF.pure p.1) =
      (ProbComp.eval (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine
          c d keyC keyD n).coins).bind fun ω =>
        (ProbComp.eval ((OracleComp.interpret
          (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
            { sk := sk, pk := pk, pkHash := BitString.ofList (hkLen n) (H n pk), seed := z }
            (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))))
          ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run ω
            ⟨pk, P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar)),
              if b then kRand else kReal⟩)).run
          { gCache := [((mStar, BitString.ofList (hkLen n) (H n pk)), (kReal, rStar))],
            jCache := [] })).bind
          fun p => _root_.PMF.pure p.1 := by
    have hite : (if b = true then List.ofFn kRand else List.ofFn kReal) =
        List.ofFn (if b = true then kRand else kReal) := by cases b <;> rfl
    have hct : (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))).val =
        P.encDet n pk (List.ofFn mStar) (List.ofFn rStar) :=
      WordPKE.toCiphertext_val (hfit' _ _ (by simp) (by simp))
    have hrep := hreplay pk (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar)))
      (if b then kRand else kReal)
      (by rw [hct]; exact mem_support_mlkemChallengeWords P keyLen hkeys mStar rStar _)
      (mlkemCacheRep P hkLen seedLen keyLen n)
      (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
        { sk := sk, pk := pk, pkHash := H_typed pk, seed := z }
        (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))))
      (mlkemCcaWordOracle P hkLen seedLen keyLen n
        { sk := sk, pk := pk, pkHash := List.ofFn (H_typed pk), seed := List.ofFn z }
        (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))).val)
      (fun op w => represents_mlkemCcaWordOracle P hkLen seedLen keyLen n pk sk hfit'
        (H_typed pk) z _ op w)
      { gCache := [((mStar, H_typed pk), (kReal, rStar))], jCache := [] }
    have hbt : BitString.ofList (hkLen n) (List.ofFn (H_typed pk)) = H_typed pk :=
      BitString.ofList_ofFn _
    conv_lhs => rw [hite, ← hct, ← hHpk, hbt, hrep]
    rw [PMF.bind_bind]; congr 1 with ω : 1; rw [PMF.bind_map]; rfl
  simp_rw [hrun]
  pmf_swap

/-- Monadic replay identity flattening nested `(MLKEMWordOp, CCAOp)` state handlers. -/
theorem run_interpret_mlkemToFoWord {α : Type}
    (H1 : MLKEMWordOp × List Bool → StateT MLKEMWordCache (WordOracleComp CCAOp) (List Bool))
    {S2 : Type} (H2 : CCAOp × List Bool → StateT S2 ProbComp (List Bool))
    (prog : WordOracleComp MLKEMWordOp α) (s1 : MLKEMWordCache) (s2 : S2) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) H2)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          H1) prog).run s1)).run s2)).map (fun ((a, _), _) => a) =
      (ProbOracleComp.runWith
        (fun q (st : MLKEMWordCache × S2) => ProbComp.eval do
          let ((out, s1'), s2') ← (OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) H2)
            (H1 q st.1)).run st.2
          return (out, (s1', s2')))
        prog (s1, s2)).map Prod.fst := by
  have hmain : (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) H2)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          H1) prog).run s1)).run s2)).map (fun ((a, _), _) => a) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun q (st : MLKEMWordCache × S2) => do
            let ((out, s1'), s2') ← (OracleComp.interpret
              (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) H2)
              (H1 q st.1)).run st.2
            return (out, (s1', s2'))))
        prog).run (s1, s2))).map Prod.fst := by
    induction prog generalizing s1 s2 with
    | pure a => simp [ProbComp.eval_pure]
    | liftBind q cont ih =>
      have hlb : PFunctor.FreeM.liftBind q cont = (OracleComp.query q >>= cont) := rfl
      rw [hlb]; rcases q with k | q
      · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, ProbComp.unifFin,
          StateT.run_lift, StateT.run_bind, ProbOracleComp.interpret_sample,
          OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map_bind, _root_.PMF.bind_bind, _root_.PMF.pure_bind]
        congr 1 with i : 1; exact ih i s1 s2
      · simp only [OracleComp.interpret_bind, OracleComp.interpret_query]
        rw [show OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            H1 (Sum.inr q) = H1 q from rfl,
          show OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun q st => do
            let res ← (OracleComp.interpret (OracleComp.sumHandler
              (fun k => StateT.lift (ProbComp.unifFin k)) H2) (H1 q st.1)).run st.2
            return (res.1.1, (res.1.2, res.2))) (Sum.inr q) =
          (fun st => do
            let res ← (OracleComp.interpret (OracleComp.sumHandler
              (fun k => StateT.lift (ProbComp.unifFin k)) H2) (H1 q st.1)).run st.2
            return (res.1.1, (res.1.2, res.2))) from rfl]
        rw [StateT.run_bind]; simp only [OracleComp.interpret_bind, StateT.run_bind]
        dsimp only [StateT.run]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure,
          _root_.PMF.map_bind, _root_.PMF.bind_bind, _root_.PMF.pure_bind]
        congr 1 with ⟨⟨r, s1'⟩, s2'⟩ : 1; exact ih r s1' s2'
  rw [hmain, ProbOracleComp.eval_run_interpret_eq_runWith]

end Cslib.Crypto.MLKEM
