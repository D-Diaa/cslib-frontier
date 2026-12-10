/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.WordOracle
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic ML-KEM ROM IND-CCA2 Security from Decision Module-LWE

This module completes the ML-KEM random-oracle IND-CCA2 security pipeline by combining:

1. Word-level `MLKEMTransform` oracle simulation and saved-coin replay
   (`CslibFrontier.Crypto.Protocols.KEM.MLKEM.WordOracle`),
2. Concrete `MLKEMTransform` ROM IND-CCA2 reduction to `FujisakiOkamoto.NotBot`
   (`CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform`),
3. Original analytic Hoeffding K-PKE `δ`-correctness and negligibility
   (`CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure`), and
4. Asymptotic Decision Module-LWE IND-CPA security
   (`indCPA_kpkeIdealCoins_of_decisionModuleLWEWith` from
   `CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic`).

## Model boundary

Inherited from `CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE`, `.Family`, `.Asymptotic`, and
`CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure`, `.FOTransform`, `.WordOracle`: this module
proves classical-ROM IND-CCA2 security (`MLKEMROMINDCCA`) for `MLKEMTransform` over the idealized
K-PKE family `kpke P` (ideal fair-coin CBD expansion and full public matrix `A`), where `(G, J)`
are modeled as independent random oracles and `H` is a polytime fixed-output-length function.

## Main results

* `Cslib.Crypto.MLKEM.mlkem_rom_indcca2_of_indCPA`: word-level ROM IND-CCA2 security of
  `MLKEMTransform` for any efficient `WordPKE` that is IND-CPA and negligibly `δ`-correct.
* `Cslib.Crypto.MLKEM.mlkem_rom_indcca2_of_moduleLWE`: asymptotic ROM IND-CCA2 security of
  `MLKEMTransform` on `kpke P` from the two Decision Module-LWE assumptions and linear-exponent
  Hoeffding noise budgets.
* `Cslib.Crypto.MLKEM.mlkem_standard_indcca2_le`: non-vacuous concrete FIPS 203 instantiation
  covering `mlkem512`, `mlkem768`, and `mlkem1024` with certified failure bound `< 1`.

## References

* `[NISTFIPS203]` §5–§7 (K-PKE and ML-KEM) and §8 (Tables 2–3, parameter sets).
* `[AvanziEtAl2021]` §1.4 (Table 1, pp. 10–11) and §4.3.1 (Theorem 1, p. 20).
* `[HofheinzHoevelmannsKiltz2017]` §3 (Fujisaki–Okamoto implicit-rejection IND-CCA2 transform).
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

namespace Cslib.Crypto.MLKEM

private noncomputable def mlkemToFoLazyHandlerGen {PK SK M R Hk Z CT K : Type}
    [DecidableEq Hk] [DecidableEq M] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (q : MLKEMROQuery M Hk Z CT) :
    StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp (MLKEMROResp R K q)
  | st => match q with
    | .G (m, h) =>
      if h = H pk then do
        let (r, ro1) ← S.romHandler (S.notBotDecaps dk) cStar (.G m) st.2
        let (k, ro2) ← S.romHandler (S.notBotDecaps dk) cStar
          (.H (false, m, S.pke.encDet pk m r)) ro1
        return ((k, r), (st.1, ro2))
      else do
        let (kr, g') ← (Cslib.memoize (fun _ => Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
          (m, h)).run st.1.gCache
        return (kr, ({ st.1 with gCache := g' }, st.2))
    | .J x => do
      let (k, j') ← (Cslib.memoize (fun _ => S.sampleKey) x).run st.1.jCache
      return (k, ({ st.1 with jCache := j' }, st.2))
    | .decaps c => do
      let (k, ro') ← S.romHandler (S.notBotDecaps dk) cStar (.decaps c) st.2
      return (k, (st.1, ro'))

private noncomputable def mlkemToFoLazyHandler (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    (n : ℕ) (H_typed : List Bool → BitString (hkLen n)) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (cStar : P.Ciphertext n) :
    (q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
      (BitString (seedLen n)) (P.Ciphertext n)) →
    StateT (MLKEMROCache (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n)) ×
      ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
        (BitString (keyLen n))) ProbComp
      (MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q) :=
  mlkemToFoLazyHandlerGen (P.finiteScheme keyLen n) H_typed pk dk cStar

private theorem roWordOracle_G (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    P.roWordOracle keyLen n (.G, w) =
      if w.length = P.msgLen n then
        roHashG (CT := List Bool) (K := List Bool) (BitString.sampleList (P.coinLen n)) w
      else pure [] := by
  funext st
  by_cases h : w.length = P.msgLen n
  · simp only [WordPKE.roWordOracle, h, ↓reduceIte]
  · simp only [WordPKE.roWordOracle, h, ↓reduceIte]
    rfl

private theorem roWordOracle_H (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    P.roWordOracle keyLen n (.H, w) =
      if P.isHQuery n w then
        roHashH (M := List Bool) (R := List Bool) (BitString.sampleList (keyLen n))
          (hQueryDecoder.decode w)
      else pure [] := by
  funext st
  by_cases h : P.isHQuery n w = true
  · simp only [WordPKE.roWordOracle, h, ↓reduceIte]
  · simp only [WordPKE.roWordOracle, h, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem liftRO_represents (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) {α : Type}
    (x' : StateT (ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
      (BitString (keyLen n))) ProbComp α)
    (x : StateT (ROCache (List Bool) (List Bool) (List Bool) (List Bool)) ProbComp (List Bool))
    {f : α → List Bool} (hx : MLKEMRepresents (foCacheRep P keyLen n) f x' x) :
    MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) f
      (fun st => do let (a, ro') ← x' st.2; return (a, (st.1, ro')))
      (fun st => do let (a, ro') ← x st.2; return (a, (st.1, ro'))) := by
  intro ⟨s1, s2⟩
  dsimp only [StateT.run, Prod.map]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  have hx' := hx s2
  dsimp only [StateT.run] at hx'
  rw [← hx', _root_.PMF.bind_map, _root_.PMF.map_bind]
  simp only [_root_.PMF.map, _root_.PMF.pure_bind, Function.comp_def]

private theorem represents_roHashG (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (m : BitString (P.msgLen n)) :
    MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
      (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
        (ProbComp.uniform (BitString (P.coinLen n))) m)
      (List.take (P.coinLen n) <$> P.roWordOracle keyLen n (.G, List.ofFn m)) := by
  simp only [roWordOracle_G, roHashG, List.length_ofFn, ↓reduceIte]
  exact (mlkemRepresents_zoomMemoize_dec (foCacheRep P keyLen n) ROCache.gCache
    (fun st c => { st with gCache := c }) ROCache.gCache
    (fun st c => { st with gCache := c }) (mlkemOfFnEmb _) List.ofFn
    (fun _ => rfl) (fun _ _ => rfl) (ProbComp.uniform (BitString (P.coinLen n)))
    (BitString.sampleList (P.coinLen n))
    (by rw [BitString.eval_sampleList, uniformList_eq_map_ofFn]) m).map_right
    (g := List.take (P.coinLen n)) |>.congr_fun fun r => List.take_of_length_le (by simp)

private theorem represents_roHashH (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (m : BitString (P.msgLen n)) (w : List Bool) (hw : w.length ≤ P.ctLen n) :
    MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
      (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
        (ProbComp.uniform (BitString (keyLen n))) (false, m, P.toCiphertext n w))
      (List.take (keyLen n) <$>
        P.roWordOracle keyLen n (.H, encHQuery (false, List.ofFn m, w))) := by
  have hx : P.isHQuery n (encHQuery (false, List.ofFn m, w)) = true := by
    unfold WordPKE.isHQuery
    rw [hQueryDecoder.decode_enc]
    simp [hw]
  simp only [roWordOracle_H, roHashH, hx, ↓reduceIte, hQueryDecoder.decode_enc]
  have hkey : mlkemFoHKeyEmb P n (false, m, P.toCiphertext n w) = (false, List.ofFn m, w) :=
    Prod.ext rfl (Prod.ext rfl (WordPKE.toCiphertext_val hw))
  have hm := (mlkemRepresents_zoomMemoize_dec (foCacheRep P keyLen n) ROCache.hCache
    (fun st c => { st with hCache := c }) ROCache.hCache
    (fun st c => { st with hCache := c }) (mlkemFoHKeyEmb P n) List.ofFn
    (fun _ => rfl) (fun _ _ => rfl) (ProbComp.uniform (BitString (keyLen n)))
    (BitString.sampleList (keyLen n))
    (by rw [BitString.eval_sampleList, uniformList_eq_map_ofFn])
    (false, m, P.toCiphertext n w)).map_right
    (g := List.take (keyLen n)) |>.congr_fun fun k => List.take_of_length_le (by simp)
  rw [hkey] at hm
  exact hm

private theorem represents_mlkemToFoWord_G_hit (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (cStar : P.Ciphertext n) (kStar : BitString (keyLen n))
    {w m h : List Bool} (hq : isMLKEMGQuery P hkLen n w = true)
    (hd : mlkemPairDecoder.decode w = (m, h)) (hm : m.length = P.msgLen n)
    (hpk1 : (h == H n pk) = true) :
    let ch := Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)
    let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
      ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
    MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) id
      (OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
          (fun p => BitString.ofList _ (H n p)) pk dk cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n .G w))
      (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) (.G, w) st.1)).run st.2
        return (out, (s1', s2'))) := by
  intro ch dkWord
  have hpkDec : (mlkemChallengeDecoder.decode ch).1 = pk := by
    simp only [ch, mlkemChallengeDecoder, Encryption.encKEMChallenge]
    exact congrArg Prod.fst (mlkemChallengeDecoder.decode_enc (pk, List.ofFn kStar, cStar.val))
  let mt := BitString.ofList (P.msgLen n) m
  have hm_eq : List.ofFn mt = m := BitString.ofFn_ofList hm
  have hpk2 : BitString.ofList (hkLen n) h = BitString.ofList (hkLen n) (H n pk) := by
    rw [beq_iff_eq.mp hpk1]
  simp only [mlkemTypedQuery, mlkemToFoLazyHandler, mlkemToFoWordHandler, hq, ↓reduceIte]
  rw [hd]
  simp only [hpkDec, hpk1, OracleComp.interpret_map, OracleComp.interpret_query]
  unfold mlkemToFoLazyHandlerGen
  intro ⟨s1, s2⟩
  dsimp only [MLKEMRepresents]
  simp only [hpk2, ↓reduceIte, StateT.run_bind, StateT.run_map, StateT.run_pure,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, Prod.map]
  dsimp only [StateT.run]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq, _root_.PMF.map,
    pmf_norm, Function.comp_def]
  have hg := represents_roHashG P keyLen n mt s2
  simp only [StateT.run_map, ProbComp.eval_map, hm_eq] at hg
  dsimp only [StateT.run] at hg
  have hL :
      ((ProbComp.eval (((P.finiteScheme keyLen n).romHandler
          ((P.finiteScheme keyLen n).notBotDecaps dk) cStar (.G mt)) s2)).bind
        fun x => (ProbComp.eval (((P.finiteScheme keyLen n).romHandler
          ((P.finiteScheme keyLen n).notBotDecaps dk) cStar
          (.H (false, mt, (P.finiteScheme keyLen n).pke.encDet pk mt x.1))) x.2)).bind
        fun x_1 => _root_.PMF.pure (encMLKEMPair (List.ofFn x_1.1, List.ofFn x.1),
          mlkemCacheRep P hkLen seedLen keyLen n s1, foCacheRep P keyLen n x_1.2)) =
      ((ProbComp.eval (((P.finiteScheme keyLen n).romHandler
          ((P.finiteScheme keyLen n).notBotDecaps dk) cStar (.G mt)) s2)).map
        (fun p => (List.ofFn p.1, foCacheRep P keyLen n p.2))).bind fun p =>
        ((P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val
          (.H, encHQuery (false, m, P.encDet n pk m (List.take (P.coinLen n) p.1)))).run
          p.2).eval.bind fun ⟨k, ro2⟩ =>
          _root_.PMF.pure (encMLKEMPair (List.take (keyLen n) k,
            List.take (P.coinLen n) p.1), mlkemCacheRep P hkLen seedLen keyLen n s1, ro2) := by
    rw [_root_.PMF.bind_map]
    refine congrArg _ (funext fun ⟨r, ro1⟩ => ?_)
    have hc := hfit _ _ (List.length_ofFn (f := mt)) (List.length_ofFn (f := r))
    have hroH := represents_roHashH P keyLen n mt
      (P.encDet n pk (List.ofFn mt) (List.ofFn r)) hc ro1
    simp only [StateT.run_map, ProbComp.eval_map, hm_eq] at hroH
    dsimp only [StateT.run, Scheme.romHandler] at hroH ⊢
    rw [← Scheme.dispatch_eq_interpret_romProgram _ _ cStar (.H _)]
    simp only [ROQuery.dispatch, OracleComp.sumHandler, WordPKE.ccaWordOracle, WordPKE.finiteScheme,
      WordPKE.finitePKE, Function.comp_def, hm_eq,
      List.take_of_length_le (show (List.ofFn r).length ≤ P.coinLen n by simp)]
    rw [show (fun x_1 : BitString (keyLen n) ×
        ROCache (BitString (P.msgLen n)) (BitString (P.coinLen n)) (P.Ciphertext n)
          (BitString (keyLen n)) =>
        _root_.PMF.pure (encMLKEMPair (List.ofFn x_1.1, List.ofFn r),
          mlkemCacheRep P hkLen seedLen keyLen n s1, foCacheRep P keyLen n x_1.2)) =
      (fun p => _root_.PMF.pure (encMLKEMPair (p.1, List.ofFn r),
        mlkemCacheRep P hkLen seedLen keyLen n s1, p.2)) ∘
        (fun p => (List.ofFn p.1, foCacheRep P keyLen n p.2)) from rfl,
      ← _root_.PMF.bind_map, hroH, _root_.PMF.bind_map]
    rfl
  rw [hL]
  have hg' : (ProbComp.eval (((P.finiteScheme keyLen n).romHandler
      ((P.finiteScheme keyLen n).notBotDecaps dk) cStar (.G mt)) s2)).map
      (fun p => (List.ofFn p.1, foCacheRep P keyLen n p.2)) =
      (ProbComp.eval (P.roWordOracle keyLen n (.G, m) (foCacheRep P keyLen n s2))).map
        (fun p => (List.take (P.coinLen n) p.1, p.2)) := by
    dsimp only [Scheme.romHandler]
    rw [← Scheme.dispatch_eq_interpret_romProgram _ _ cStar (.G mt)]
    simpa [ROQuery.dispatch, OracleComp.sumHandler, WordPKE.finiteScheme, WordPKE.finitePKE]
      using hg
  rw [hg', _root_.PMF.bind_map]
  refine congrArg _ (funext fun ⟨r_w, ro1⟩ => ?_)
  dsimp only [Function.comp_def, WordPKE.ccaWordOracle, StateT.run]
  simp only [List.take_take, min_self]

private theorem represents_mlkemToFoWord_G (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hHpk : (H n pk).length = hkLen n) (cStar : P.Ciphertext n) (kStar : BitString (keyLen n))
    (w : List Bool) :
    let ch := Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)
    let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
      ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
    MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) id
      (OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
          (fun p => BitString.ofList _ (H n p)) pk dk cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n .G w))
      (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) (.G, w) st.1)).run st.2
        return (out, (s1', s2'))) := by
  intro ch dkWord
  by_cases hq : isMLKEMGQuery P hkLen n w = true
  · have hy := hq
    unfold isMLKEMGQuery at hy
    rcases hd : mlkemPairDecoder.decode w with ⟨m, h⟩
    rw [hd] at hy
    simp only [Bool.and_eq_true, beq_iff_eq] at hy
    obtain ⟨⟨_, hm⟩, hh⟩ := hy
    by_cases hpk1 : (h == H n pk) = true
    · exact represents_mlkemToFoWord_G_hit P H hkLen seedLen keyLen n pk dk hfit cStar kStar
        hq hd hm hpk1
    · have hpkDec : (mlkemChallengeDecoder.decode ch).1 = pk := by
        simp only [ch, mlkemChallengeDecoder, Encryption.encKEMChallenge]
        exact congrArg Prod.fst (mlkemChallengeDecoder.decode_enc (pk, List.ofFn kStar, cStar.val))
      have hpk1' : (h == H n pk) = false := Bool.eq_false_iff.mpr hpk1
      have hpk2 : BitString.ofList (hkLen n) h ≠ BitString.ofList (hkLen n) (H n pk) := by
        intro hcon
        have heq : h = H n pk := by
          rw [← BitString.ofFn_ofList hh, ← BitString.ofFn_ofList hHpk, hcon]
        simp [heq] at hpk1'
      simp only [mlkemTypedQuery, mlkemToFoLazyHandler, mlkemToFoWordHandler, hq, ↓reduceIte]
      rw [hd]
      simp only [hpkDec, OracleComp.interpret_map, OracleComp.interpret_query]
      unfold mlkemToFoLazyHandlerGen
      refine MLKEMRepresents.map_left ?_
      intro ⟨s1, s2⟩
      dsimp only [MLKEMRepresents]
      simp only [hpk1', hpk2, ↓reduceIte, Bool.false_eq_true, ProbOracleComp.interpret_sample,
        OracleComp.run_interpret_lift, ProbComp.interpret_unifFin]
      dsimp only [StateT.run, WordPKE.finiteScheme, WordPKE.finitePKE, Prod.map, mlkemCacheRep]
      simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq, _root_.PMF.map,
        pmf_norm, Function.comp_def]
      have hg := congrArg
        (_root_.PMF.map (fun q => (encMLKEMPair q.1, q.2, foCacheRep P keyLen n s2)))
        (represents_mlkemWordRO_G P hkLen seedLen keyLen n
          (BitString.ofList (P.msgLen n) m) (BitString.ofList (hkLen n) h) s1)
      dsimp only [MLKEMRepresents, StateT.run, mlkemCacheRep] at hg
      simp only [mlkemGKeyEmb, mlkemOfFnEmb, Function.Embedding.prodMap, Prod.map,
        Function.Embedding.coeFn_mk, BitString.ofFn_ofList hm, BitString.ofFn_ofList hh,
        PMF.map_comp, Function.comp_def] at hg ⊢
      simpa [StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
        _root_.PMF.map, pmf_norm] using hg
  · simp only [mlkemTypedQuery, OracleComp.interpret_pure, mlkemToFoWordHandler, hq,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.interpret_sample, StateT.run_pure]
    exact MLKEMRepresents.pure (f := id) []

private theorem represents_mlkemToFoWord_J (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (cStar : P.Ciphertext n) (kStar : BitString (keyLen n)) (w : List Bool) :
    let ch := Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)
    let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
      ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
    MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) id
      (OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
          (fun p => BitString.ofList _ (H n p)) pk dk cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n .J w))
      (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) (.J, w) st.1)).run st.2
        return (out, (s1', s2'))) := by
  intro ch dkWord
  simp only [mlkemTypedQuery]
  split_ifs with hq
  · have hy := hq
    unfold isMLKEMJQuery at hy
    rcases hd : mlkemPairDecoder.decode w with ⟨z', c⟩
    rw [hd] at hy
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hy
    obtain ⟨⟨_, hz⟩, hc⟩ := hy
    refine MLKEMRepresents.map_left ?_
    intro ⟨s1, s2⟩
    simp only [mlkemToFoLazyHandler, mlkemToFoWordHandler, hq, ↓reduceIte, hd]
    unfold mlkemToFoLazyHandlerGen
    dsimp only [MLKEMRepresents]
    simp only [ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift,
      ProbComp.interpret_unifFin]
    dsimp only [StateT.run, WordPKE.finiteScheme, Prod.map, mlkemCacheRep]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq, _root_.PMF.map,
      pmf_norm, Function.comp_def]
    have hj := congrArg
      (_root_.PMF.map (fun q => (q.1, (q.2.1, q.2.2), foCacheRep P keyLen n s2)))
      (represents_mlkemWordRO_J P hkLen seedLen keyLen n
        (BitString.ofList _ z') (P.toCiphertext n c) s1)
    dsimp only [MLKEMRepresents, StateT.run, mlkemCacheRep] at hj
    simp only [mlkemJKeyEmb, mlkemOfFnEmb, Function.Embedding.prodMap, Prod.map,
      Function.Embedding.coeFn_mk, Function.Embedding.subtype_apply,
      BitString.ofFn_ofList hz, WordPKE.toCiphertext_val hc, PMF.map_comp,
      Function.comp_def] at hj ⊢
    have hbeq : (@Subtype.instBEq (List Bool) (fun x => x.length ≤ P.ctLen n) inferInstance) =
        instBEqOfDecidableEq :=
      congrArg BEq.mk (funext₂ fun a b => Bool.eq_iff_iff.mpr (by simp [Subtype.ext_iff]))
    rw [hbeq] at hj
    simpa [StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      _root_.PMF.map, pmf_norm] using hj
  · simp only [OracleComp.interpret_pure, mlkemToFoWordHandler, hq, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.interpret_sample, StateT.run_pure]
    exact MLKEMRepresents.pure (f := id) []

private theorem represents_mlkemToFoWord_decapsM (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (pk : List Bool) (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk) {w : List Bool} (hw : w.length ≤ P.ctLen n) :
    let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
      ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
    MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
      (OracleComp.interpret (OracleComp.sumHandler
        (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
          (ProbComp.uniform (BitString (P.coinLen n))))
        (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
          (ProbComp.uniform (BitString (keyLen n)))))
        ((P.finiteScheme keyLen n).decapsNotBotM
          (fun m => OracleComp.query (Sum.inl m))
          (fun x => OracleComp.query (Sum.inr (false, x))) dk (P.toCiphertext n w)))
      (OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbComp.unifFin k)) (P.roWordOracle keyLen n))
        ((P.scheme keyLen n).decapsNotBotM
          (fun m => P.queryG n m) (fun mc => queryH keyLen n mc) dkWord w)) := by
  intro dkWord
  have hdec : (P.finitePKE n).dec dk.sk (P.toCiphertext n w) =
      (P.dec n dk.sk w).bind fun m =>
        if m.length = P.msgLen n then some (BitString.ofList _ m) else none := by
    simp only [WordPKE.finitePKE, WordPKE.toCiphertext_val hw]
  simp only [Scheme.decapsNotBotM_eq, WordPKE.finiteScheme, WordPKE.scheme,
    WordPKE.toExplicitCoin, hdec]
  cases hD : P.dec n dk.sk w with
  | none =>
    simp only [Option.bind_none, Option.filter_none, OracleComp.interpret_query]
    convert represents_roHashH P keyLen n dk.fallback w hw using 1
    simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query, dkWord]
  | some m =>
    by_cases hm : m.length = P.msgLen n
    · obtain ⟨m, rfl⟩ : ∃ m', m = List.ofFn m' := ⟨_, (BitString.ofFn_ofList hm).symm⟩
      simp only [Option.bind_some, Option.filter_some, List.length_ofFn, ↓reduceIte,
        BitString.ofList_ofFn, beq_self_eq_true, OracleComp.interpret_bind,
        OracleComp.interpret_query, WordPKE.queryG, OracleComp.interpret_map]
      have hGw' : MLKEMRepresents (foCacheRep P keyLen n) List.ofFn
          ((OracleComp.sumHandler
            (roHashG (CT := P.Ciphertext n) (K := BitString (keyLen n))
              (ProbComp.uniform (BitString (P.coinLen n))))
            (roHashH (M := BitString (P.msgLen n)) (R := BitString (P.coinLen n))
              (ProbComp.uniform (BitString (keyLen n))))) (Sum.inl m))
          (List.take (P.coinLen n) <$> OracleComp.interpret (OracleComp.sumHandler
            (fun k => StateT.lift (ProbComp.unifFin k)) (P.roWordOracle keyLen n))
            (ProbOracleComp.query (.G, List.ofFn m))) := by
        dsimp only [OracleComp.sumHandler]
        simp only [ProbOracleComp.interpret_query]
        exact represents_roHashG P keyLen n m
      refine MLKEMRepresents.bind (hx := hGw') (k := fun r_w =>
        OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbComp.unifFin k)) (P.roWordOracle keyLen n))
          (if P.encDet n dkWord.pk (List.ofFn m) r_w = w then
            queryH keyLen n (List.ofFn m, w)
          else queryH keyLen n (dkWord.fallback, w))) fun r => ?_
      have hiff := WordPKE.toCiphertext_inj (P := P) (hdk ▸ hfit _ _
        (List.length_ofFn (f := m)) (List.length_ofFn (f := r))) hw
      have hfe : (P.finitePKE n).encDet dk.pk m r = P.toCiphertext n w ↔
          P.encDet n dkWord.pk (List.ofFn m) (List.ofFn r) = w := by
        change P.toCiphertext n (P.encDet n dk.pk (List.ofFn m) (List.ofFn r)) =
          P.toCiphertext n w ↔ _
        exact hiff
      split_ifs with h1 h2 h2
      · simp only [OracleComp.interpret_query]
        convert represents_roHashH P keyLen n m w hw using 1
        simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query]
      · exact absurd (hfe.mp h1) h2
      · exact absurd (hfe.mpr h2) h1
      · simp only [OracleComp.interpret_query]
        convert represents_roHashH P keyLen n dk.fallback w hw using 1
        simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query, dkWord]
    · have hm' : (m.length == P.msgLen n) = false := by simpa using hm
      simp only [Option.bind_some, Option.filter_some, hm, hm', ↓reduceIte,
        Bool.false_eq_true, OracleComp.interpret_query]
      convert represents_roHashH P keyLen n dk.fallback w hw using 1
      simp only [queryH, OracleComp.interpret_map, ProbOracleComp.interpret_query, dkWord]

private theorem represents_mlkemToFoWord_decaps (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk) (cStar : P.Ciphertext n) (kStar : BitString (keyLen n)) (w : List Bool) :
    let ch := Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)
    let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
      ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
    MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) id
      (OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
          (fun p => BitString.ofList _ (H n p)) pk dk cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n .decaps w))
      (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) (.decaps, w) st.1)).run st.2
        return (out, (s1', s2'))) := by
  intro ch dkWord
  simp only [mlkemTypedQuery, mlkemToFoWordHandler, OracleComp.interpret_bind,
    OracleComp.interpret_map]
  by_cases hw : w.length ≤ P.ctLen n
  · simp only [hw, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query,
      mlkemToFoLazyHandler]
    refine MLKEMRepresents.map_left ?_
    have htake : ∀ o : Option (BitString (keyLen n)),
        List.take (keyLen n + 1) (encOption encBits (Option.map List.ofFn o)) =
          encOption encBits (Option.map List.ofFn o) := by
      rintro (_ | k)
      · simp [encOption_none]
      · simp [encOption_some,
          List.take_of_length_le (show (List.ofFn k).length ≤ keyLen n by simp)]
    have hroDec : MLKEMRepresents (foCacheRep P keyLen n)
        (fun k => encOption encBits (Option.map List.ofFn k))
        ((P.finiteScheme keyLen n).romHandler ((P.finiteScheme keyLen n).notBotDecaps dk)
          cStar (.decaps (P.toCiphertext n w)))
        (List.take (keyLen n + 1) <$>
          P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val (.decaps, w)) := by
      dsimp only [Scheme.romHandler]
      by_cases hc : w = cStar.val
      · have hc' : P.toCiphertext n w = cStar :=
          Subtype.ext (by rw [WordPKE.toCiphertext_val hw, hc])
        rw [← Scheme.dispatch_eq_interpret_romProgram _ _ cStar (.decaps (P.toCiphertext n w))]
        intro ro
        simp only [ROQuery.dispatch, hc', ↓reduceIte]
        simp only [hc, ↓reduceIte, WordPKE.ccaWordOracle, StateT.run_map, StateT.run_pure,
          ProbComp.eval_map, ProbComp.eval_pure, _root_.PMF.map, _root_.PMF.pure_bind,
          Function.comp_def, Option.map_none, encOption_none]
        rfl
      · have hc' : P.toCiphertext n w ≠ cStar :=
          fun h => hc (by rw [← h, WordPKE.toCiphertext_val hw])
        rw [← Scheme.dispatch_eq_interpret_romProgram _ _ cStar (.decaps (P.toCiphertext n w))]
        simp only [ROQuery.dispatch, hc', ↓reduceIte, hc, WordPKE.ccaWordOracle,
          Scheme.notBotDecaps, WordPKE.decapsNotBot, WordPKE.withRO, hw]
        intro ro
        have hdM := represents_mlkemToFoWord_decapsM P keyLen n pk dk hfit hdk hw ro
        simp only [OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
          WordPKE.finiteScheme, WordPKE.finitePKE, _root_.PMF.map_comp]
        rw [← hdM, _root_.PMF.map_comp]
        congr 1
        funext ⟨k, ro'⟩
        exact Prod.ext (htake (some k)).symm rfl
    intro ⟨s1, s2⟩
    have hro := (liftRO_represents P hkLen seedLen keyLen n _ _ hroDec).congr_fun
      (fun _ => rfl) ⟨s1, s2⟩
    dsimp only [MLKEMRepresents, Prod.map] at hro ⊢
    unfold mlkemToFoLazyHandlerGen
    simp only [ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
      StateT.run_map, StateT.run_pure] at hro ⊢
    dsimp only [StateT.run] at hro ⊢
    dsimp only [Functor.map, StateT.map] at hro
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, id_eq, _root_.PMF.map,
      pmf_norm, Function.comp_def] at hro ⊢
    exact hro
  · have hc : w ≠ cStar.val := fun h => hw (h ▸ cStar.property)
    intro ⟨s1, s2⟩
    dsimp only [MLKEMRepresents, Prod.map]
    simp only [hw, ↓reduceIte, ProbOracleComp.interpret_query, WordPKE.ccaWordOracle, hc,
      WordPKE.withRO, WordPKE.decapsNotBot, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_map, StateT.run_pure]
    dsimp only [StateT.run]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, _root_.PMF.map,
      _root_.PMF.pure_bind, Function.comp_def, encOption_none, List.take_nil, id_eq]

private theorem represents_mlkemToFoWordComposed (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (hdk : dk.pk = pk) (hHpk : (H n pk).length = hkLen n)
    (cStar : P.Ciphertext n) (kStar : BitString (keyLen n)) (op : MLKEMWordOp) (w : List Bool) :
    let ch := Encryption.encKEMChallenge (pk, List.ofFn kStar, cStar.val)
    let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) :=
      ⟨dk.sk, dk.pk, List.ofFn dk.fallback⟩
    MLKEMRepresents (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)) id
      (OracleComp.interpret (mlkemToFoLazyHandler P hkLen seedLen keyLen n
          (fun p => BitString.ofList _ (H n p)) pk dk cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n op w))
      (fun st => do
        let ((out, s1'), s2') ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
          (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) (op, w) st.1)).run st.2
        return (out, (s1', s2'))) := by
  cases op with
  | G => exact represents_mlkemToFoWord_G P H hkLen seedLen keyLen n pk dk hfit hHpk cStar kStar w
  | J => exact represents_mlkemToFoWord_J P H hkLen seedLen keyLen n pk dk cStar kStar w
  | decaps =>
    exact represents_mlkemToFoWord_decaps P H hkLen seedLen keyLen n pk dk hfit hdk cStar kStar w

private noncomputable def mlkemTotalTables {M R Hk Z CT K : Type} [DecidableEq M] [DecidableEq Hk]
    [DecidableEq Z] [DecidableEq CT] (st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K) :
    RandomOracle.Cache
      ((((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
        (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)) :=
  RandomOracle.Cache.sum
    (RandomOracle.Cache.sum
      (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache) (RandomOracle.ofList st.1.jCache))
      (RandomOracle.ofList st.2.gCache))
    (RandomOracle.ofList st.2.hCache)

private noncomputable def mlkemTotalHandler {PK SK M R Hk Z CT K : Type}
    [DecidableEq Hk] [DecidableEq M] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) :
    (q : ((M × Hk ⊕ Z × CT) ⊕ M) ⊕ Bool × M × CT) →
      StateT (MLKEMROCache M R Hk Z CT K × ROCache M R CT K) ProbComp
        (((((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
          (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)) q) :=
  OracleComp.sumHandler
    (OracleComp.sumHandler
      (OracleComp.sumHandler
        (fun x => RandomOracle.zoomStateT (fun st => st.1.gCache)
          (fun st c => ({ st.1 with gCache := c }, st.2))
          (Cslib.memoize (fun _ => Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins) x))
        (fun x => RandomOracle.zoomStateT (fun st => st.1.jCache)
          (fun st c => ({ st.1 with jCache := c }, st.2))
          (Cslib.memoize (fun _ => S.sampleKey) x)))
      (fun m => RandomOracle.zoomStateT (fun st => st.2.gCache)
        (fun st c => (st.1, { st.2 with gCache := c }))
        (Cslib.memoize (fun _ => S.pke.sampleCoins) m)))
    (fun x => RandomOracle.zoomStateT (fun st => st.2.hCache)
      (fun st c => (st.1, { st.2 with hCache := c }))
      (Cslib.memoize (fun _ => S.sampleKey) x))

private abbrev MLKEMTotalSpec (M R Hk Z CT K : Type) :
    OracleSpec (((M × Hk ⊕ Z × CT) ⊕ M) ⊕ Bool × M × CT) :=
  (((fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)) ⊕ₒ
    (fun _ : M => R)) ⊕ₒ (fun _ : Bool × M × CT => K)

private def mlkemTotalProg {PK SK M R Hk Z CT K : Type}
    [DecidableEq Hk] [DecidableEq CT] (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK)
    (dk : ImplicitSK PK SK M) (cStar : CT) :
    (q : MLKEMROQuery M Hk Z CT) →
      OracleComp (MLKEMTotalSpec M R Hk Z CT K) (MLKEMROResp R K q)
  | .G (m, h) =>
    if h = H pk then do
      let r ← OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inr m))
      let k ← OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K)
        (.inr (false, m, S.pke.encDet pk m r))
      return (k, r)
    else OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inl (.inl (m, h))))
  | .J x => OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inl (.inr x)))
  | .decaps c =>
    if c = cStar then pure none
    else some <$> S.decapsNotBotM
      (fun m => OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inl (.inr m)))
      (fun mc => OracleComp.query (spec := MLKEMTotalSpec M R Hk Z CT K) (.inr (false, mc))) dk c

private theorem mlkemTotalHandler_answer {PK SK M R Hk Z CT K : Type}
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) :
    ∀ q st,
      (ProbComp.eval (mlkemTotalHandler S q st)).map (fun z => (z.1, mlkemTotalTables z.2)) =
        RandomOracle.answer (OracleComp.sumHandler
          (OracleComp.sumHandler
            (OracleComp.sumHandler
              (fun _ : M × Hk => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins))
              (fun _ : Z × CT => ProbComp.eval S.sampleKey))
            (fun _ : M => ProbComp.eval S.pke.sampleCoins))
          (fun _ : Bool × M × CT => ProbComp.eval S.sampleKey))
          q (mlkemTotalTables st) := by
  rintro (((x | x) | x) | x) st
  · simp only [mlkemTotalHandler, mlkemTotalTables, RandomOracle.answer_sum_inl,
      _root_.PMF.map_comp, Function.comp_def]
    exact RandomOracle.eval_zoom_memoize_map
      (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.1.gCache)
      (fun st c => ({ st.1 with gCache := c }, st.2)) _ x st (fun v => v) mlkemTotalTables
      (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
        (RandomOracle.Cache.sum c (RandomOracle.ofList st.1.jCache))
        (RandomOracle.ofList st.2.gCache)) (RandomOracle.ofList st.2.hCache))
      (fun _ => rfl)
  · simp only [mlkemTotalHandler, mlkemTotalTables, RandomOracle.answer_sum_inl,
      RandomOracle.answer_sum_inr, _root_.PMF.map_comp, Function.comp_def]
    exact RandomOracle.eval_zoom_memoize_map
      (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.1.jCache)
      (fun st c => ({ st.1 with jCache := c }, st.2)) _ x st (fun v => v) mlkemTotalTables
      (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
        (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache) c)
        (RandomOracle.ofList st.2.gCache)) (RandomOracle.ofList st.2.hCache))
      (fun _ => rfl)
  · simp only [mlkemTotalHandler, mlkemTotalTables, RandomOracle.answer_sum_inl,
      RandomOracle.answer_sum_inr, _root_.PMF.map_comp, Function.comp_def]
    exact RandomOracle.eval_zoom_memoize_map
      (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.2.gCache)
      (fun st c => (st.1, { st.2 with gCache := c })) _ x st (fun v => v) mlkemTotalTables
      (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
        (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache)
          (RandomOracle.ofList st.1.jCache)) c)
        (RandomOracle.ofList st.2.hCache))
      (fun _ => rfl)
  · simp only [mlkemTotalHandler, mlkemTotalTables, RandomOracle.answer_sum_inr]
    exact RandomOracle.eval_zoom_memoize_map
      (fun st : MLKEMROCache M R Hk Z CT K × ROCache M R CT K => st.2.hCache)
      (fun st c => (st.1, { st.2 with hCache := c })) _ x st (fun v => v) mlkemTotalTables
      (fun c => RandomOracle.Cache.sum (RandomOracle.Cache.sum
        (RandomOracle.Cache.sum (RandomOracle.ofList st.1.gCache)
          (RandomOracle.ofList st.1.jCache))
        (RandomOracle.ofList st.2.gCache)) c)
      (fun _ => rfl)

private theorem mlkemToFoLazyHandlerGen_eq_interpret_total {PK SK M R Hk Z CT K : Type}
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (prog : OracleComp (MLKEMROResp R K) Bool) :
    OracleComp.interpret (mlkemToFoLazyHandlerGen S H pk dk cStar) prog =
      OracleComp.interpret (mlkemTotalHandler (Hk := Hk) (Z := Z) S)
        (OracleComp.interpret (mlkemTotalProg S H pk dk cStar) prog) := by
  have hstBind : ∀ {α β σ : Type} (x : StateT σ ProbComp α) (f : α → StateT σ ProbComp β)
      (s : σ), (x >>= f) s = x s >>= fun p => f p.1 p.2 := fun _ _ _ => rfl
  have hstPure : ∀ {α σ : Type} (a : α) (s : σ),
      (pure a : StateT σ ProbComp α) s = pure (a, s) := fun _ _ => rfl
  have hstMap : ∀ {α β σ : Type} (f : α → β) (x : StateT σ ProbComp α) (s : σ),
      (f <$> x) s = x s >>= fun p => pure (f p.1, p.2) := fun _ _ _ => rfl
  conv_rhs => rw [OracleComp.interpret_interpret]
  congr 1
  funext q
  cases q with
  | G x =>
    rcases x with ⟨m, h⟩
    funext st
    dsimp only [mlkemToFoLazyHandlerGen, mlkemTotalProg]
    split_ifs with hh
    · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        mlkemTotalHandler, OracleComp.sumHandler, Scheme.romHandler, romProgram, ROQuery.dispatch,
        roHashG, roHashH, RandomOracle.zoomStateT, hstBind, hstPure, bind_assoc, pure_bind]
    · simp only [OracleComp.interpret_query]
      rfl
  | J x =>
    funext st
    dsimp only [mlkemToFoLazyHandlerGen, mlkemTotalProg]
    simp only [OracleComp.interpret_query]
    rfl
  | decaps c =>
    funext st
    dsimp only [mlkemToFoLazyHandlerGen, mlkemTotalProg, Scheme.romHandler, romProgram,
      ROQuery.dispatch]
    by_cases hc : c = cStar
    · simp only [hc, ↓reduceIte]
      rfl
    · simp only [hc, ↓reduceIte, OracleComp.interpret_map, Scheme.notBotDecaps,
        Scheme.decapsNotBotM_eq]
      cases hdec : S.pke.dec dk.sk c with
      | none =>
        simp only [OracleComp.interpret_query, OracleComp.sumHandler, mlkemTotalHandler, roHashH,
          RandomOracle.zoomStateT, hstMap, bind_assoc, pure_bind]
      | some m' =>
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
          mlkemTotalHandler, roHashG, RandomOracle.zoomStateT, hstBind, hstMap, bind_assoc,
          pure_bind]
        congr 1
        funext ⟨r, g'⟩
        split_ifs <;> simp [OracleComp.interpret_query, RandomOracle.zoomStateT, roHashH,
          OracleComp.sumHandler]

private theorem eval_mlkemToFoLazy_eq_eager {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) (dk : ImplicitSK PK SK M) (cStar : CT)
    (mStar : M) (rStar : R) (kReal : K) (prog : OracleComp (MLKEMROResp R K) Bool) :
    let dG_m : M × Hk → PMF (K × R) :=
      fun _ => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
    let dJ_m : Z × CT → PMF K := fun _ => ProbComp.eval S.sampleKey
    let dG_fo : M → PMF R := fun _ => ProbComp.eval S.pke.sampleCoins
    let dH_fo : Bool × M × CT → PMF K := fun _ => ProbComp.eval S.sampleKey
    (ProbComp.eval ((OracleComp.interpret (mlkemToFoLazyHandlerGen S H pk dk cStar) prog).run
        ({ gCache := [], jCache := [] },
          { gCache := [(mStar, rStar)],
            hCache := [((false, mStar, cStar), kReal)] }))).map Prod.fst =
      (pi dG_m).bind fun gAux => (pi dJ_m).bind fun jTbl =>
      (pi (Function.update dG_fo mStar (_root_.PMF.pure rStar))).bind fun G_fo =>
      (pi (Function.update dH_fo (false, mStar, cStar) (_root_.PMF.pure kReal))).bind fun H_fo =>
        OracleComp.interpret (S.eagerHandler G_fo H_fo dk cStar)
          (OracleComp.interpret (mlkemToFoHandler S.pke.encDet H gAux jTbl pk) prog) := by
  intro dG_m dJ_m dG_fo dH_fo
  have hnilG : pi dG_m = RandomOracle.complete dG_m (RandomOracle.ofList []) := by
    rw [RandomOracle.ofList_nil]
    rfl
  have hnilJ : pi dJ_m = RandomOracle.complete dJ_m (RandomOracle.ofList []) := by
    rw [RandomOracle.ofList_nil]
    rfl
  rw [mlkemToFoLazyHandlerGen_eq_interpret_total,
    RandomOracle.eval_run_interpret_eq_complete_bind _ _ mlkemTotalTables
      (mlkemTotalHandler_answer S)]
  dsimp only [mlkemTotalTables]
  rw [← RandomOracle.complete_ofList_singleton (distribution := dG_fo) mStar rStar,
    ← RandomOracle.complete_ofList_singleton (distribution := dH_fo) (false, mStar, cStar) kReal,
    hnilG, hnilJ, ← RandomOracle.bind_complete_sum, ← RandomOracle.bind_complete_sum,
    ← RandomOracle.bind_complete_sum]
  congr 1 with T : 1
  have hsplit : (fun q : ((M × Hk ⊕ Z × CT) ⊕ M) ⊕ Bool × M × CT => _root_.PMF.pure (T q)) =
      OracleComp.sumHandler
        (OracleComp.sumHandler
          (OracleComp.sumHandler (fun x => _root_.PMF.pure (T (.inl (.inl (.inl x)))))
            (fun x => _root_.PMF.pure (T (.inl (.inl (.inr x))))))
          (fun x => _root_.PMF.pure (T (.inl (.inr x)))))
        (fun x => _root_.PMF.pure (T (.inr x))) := by
    funext x
    rcases x with ((x | x) | x) | x <;> rfl
  rw [hsplit]
  conv_lhs => rw [OracleComp.interpret_interpret]
  conv_rhs => rw [OracleComp.interpret_interpret]
  refine congrArg (OracleComp.interpret · prog) (funext fun q => ?_)
  cases q with
  | G x =>
    rcases x with ⟨m, h⟩
    dsimp only [mlkemToFoHandler, mlkemTotalProg]
    split_ifs with hh <;> simp [Scheme.eagerHandler, ROQuery.dispatch]
  | J x => simp [mlkemToFoHandler, mlkemTotalProg]
  | decaps c =>
    dsimp only [mlkemToFoHandler, mlkemTotalProg]
    by_cases hc : c = cStar
    · simp [hc, Scheme.eagerHandler, ROQuery.dispatch]
    · simp only [hc, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query,
        Scheme.eagerHandler, ROQuery.dispatch, Scheme.decapsNotBotM_eq]
      cases hdec : S.pke.dec dk.sk c with
      | none => simp [Scheme.decapsNotBot_eq, decT_eq, hdec, OracleComp.interpret_query]
      | some m' =>
        simp only [Scheme.decapsNotBot_eq, decT_eq, hdec, encT]
        by_cases hre : S.pke.encDet dk.pk m' (T (.inl (.inr m'))) = c <;>
          simp [hre, OracleComp.interpret_query]

private noncomputable def secGTable {PK SK M R Hk CT K : Type}
    [Fintype M] [Fintype Hk] [Finite R] [Finite K]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K) :
    PMF (M × Hk → K × R) :=
  pi fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)

private noncomputable def secJTable {Z CT K : Type} [Fintype Z] [Fintype CT] [Finite K]
    (sampleKey : ProbComp K) : PMF (Z × CT → K) :=
  pi fun _ => ProbComp.eval sampleKey

private theorem eval_play_mlkemToFo_eq_eager {P : WordPKE} {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} {n : ℕ} [Fintype (P.Ciphertext n)] {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (b : Bool) :
    let S := P.finiteScheme keyLen n
    let H_typed (pk : List Bool) : BitString (hkLen n) := BitString.ofList _ (H n pk)
    let A_t := mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n
    let B_t := mlkemToFoAdversary (P.finitePKE n).encDet (P.finitePKE n).sampleCoins
      (ProbComp.uniform (BitString (keyLen n))) H_typed A_t
    ProbComp.eval (B_t.play S.roIndCcaGame b) =
      (ProbComp.eval A_t.coins).bind fun ω =>
      (ProbComp.eval S.keyGenNotBot).bind fun ⟨pk, dk⟩ =>
      (secGTable (P.finitePKE n) S.sampleKey).bind fun gAux =>
      (secJTable S.sampleKey).bind fun jTbl =>
      S.coinTable.bind fun G_fo =>
      (S.keyTable (Bool × BitString (P.msgLen n) × P.Ciphertext n)).bind fun H_fo =>
      (ProbComp.eval S.sampleMsg).bind fun mStar =>
      (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := (P.finitePKE n).encDet pk mStar (G_fo mStar)
        let kReal := H_fo (false, mStar, cStar)
        OracleComp.interpret (S.eagerHandler G_fo H_fo dk cStar)
          (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
            (A_t.run ω ⟨pk, cStar, if b then kRand else kReal⟩)) := by
  intro S H_typed A_t B_t
  have hg : (ProbComp.eval (OracleComp.replicateFin
      (Fintype.card (BitString (P.msgLen n) × BitString (hkLen n)))
      (Prod.mk <$> ProbComp.uniform (BitString (keyLen n)) <*> (P.finitePKE n).sampleCoins))).map
      (fun f x => f (Fintype.equivFin _ x)) = secGTable (P.finitePKE n) S.sampleKey := by
    rw [ProbComp.eval_replicateFin]
    exact pi_map_comp_equiv _ (Fintype.equivFin _)
  have hj : (ProbComp.eval (OracleComp.replicateFin
      (Fintype.card (BitString (seedLen n) × P.Ciphertext n))
      (ProbComp.uniform (BitString (keyLen n))))).map
      (fun f x => f (Fintype.equivFin _ x)) = secJTable S.sampleKey := by
    rw [ProbComp.eval_replicateFin]
    exact pi_map_comp_equiv _ (Fintype.equivFin _)
  simp only [RandomizedROAdversary.play, S.eval_roIndCcaGame_eq_eagerIndCcaGame, B_t,
    mlkemToFoAdversary, ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.bind_bind,
    _root_.PMF.pure_bind, Scheme.eagerIndCcaGame, monad_bind_eq_bind, Scheme.encapsNotBot,
    Scheme.encapsBot, encT]
  pmf_hoist (ProbComp.eval A_t.coins)
  congr 1 with ω : 1
  pmf_hoist (ProbComp.eval S.keyGenNotBot)
  congr 1 with ⟨pk, dk⟩ : 1
  rw [← hg, _root_.PMF.bind_map]
  congr 1 with gAux : 1
  dsimp only [Function.comp_def]
  rw [← hj, _root_.PMF.bind_map]
  rfl

private theorem eval_encapsWord_fo_eq (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool)
    (hfit' : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n) :
    ProbComp.eval ((P.withRO keyLen n (P.encaps keyLen n pk)).run {}) =
      (ProbComp.eval (ProbComp.uniform (BitString (P.msgLen n)))).bind fun mStar =>
      (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).bind fun rStar =>
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kReal =>
        PMF.pure ((((P.finitePKE n).encDet pk mStar rStar).val, List.ofFn kReal),
          foCacheRep P keyLen n
            ⟨[(mStar, rStar)],
              [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩) := by
  rw [WordPKE.withRO, ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [WordPKE.encaps, ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
    uniformList_eq_map_ofFn, PMF.bind_map]
  congr 1 with mStar : 1
  have hG : ProbOracleComp.runWith (fun q st => ProbComp.eval (P.roWordOracle keyLen n q st))
      (P.queryG n (List.ofFn mStar)) {} =
      (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).map fun r =>
        (List.ofFn r, { gCache := [(List.ofFn mStar, List.ofFn r)] }) := by
    simp only [WordPKE.queryG, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      WordPKE.roWordOracle, List.length_ofFn, ↓reduceIte, roHashG, RandomOracle.zoomStateT,
      memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      uniformList_eq_map_ofFn, _root_.PMF.map, pmf_norm, Function.comp_def]
    congr 1
    funext r
    simp [List.take_of_length_le (show (List.ofFn r).length ≤ P.coinLen n by simp)]
  simp only [Function.comp_def, ProbOracleComp.runWith_bind, hG, PMF.bind_map]
  congr 1 with rStar : 1
  have hc := hfit' _ _ (List.length_ofFn (f := mStar)) (List.length_ofFn (f := rStar))
  have hx : P.isHQuery n (encHQuery (false, List.ofFn mStar,
      P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))) = true := by
    unfold WordPKE.isHQuery
    rw [hQueryDecoder.decode_enc]
    simp [hc]
  simp only [queryH, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    WordPKE.roWordOracle, hx, ↓reduceIte, hQueryDecoder.decode_enc, ProbOracleComp.runWith_pure,
    roHashH, RandomOracle.zoomStateT, memoize, List.lookup, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, uniformList_eq_map_ofFn, _root_.PMF.map,
    pmf_norm, Function.comp_def]
  congr 1 with kReal : 1
  simp only [foCacheRep, WordPKE.finitePKE, mlkemFoHKeyEmb, mlkemOfFnEmb,
    Function.Embedding.prodMap, Function.Embedding.refl, Function.Embedding.subtype_apply,
    Function.Embedding.coeFn_mk, Prod.map, List.map, id_eq, WordPKE.toCiphertext_val hc,
    List.take_of_length_le (show (List.ofFn kReal).length ≤ keyLen n by simp)]

private theorem eval_run_mlkemToFoWord_eq {P : WordPKE} {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n) {n : ℕ}
    [Fintype (P.Ciphertext n)] {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) (b : Bool)
    {pk sk : List Bool} (hkeys : (pk, sk) ∈ (ProbComp.eval (P.keyGen n)).support)
    (hfit' : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (fallback mStar : BitString (P.msgLen n)) (rStar : BitString (P.coinLen n))
    (kReal kRand : BitString (keyLen n)) :
    let S := P.finiteScheme keyLen n
    let H_typed (pk : List Bool) : BitString (hkLen n) := BitString.ofList _ (H n pk)
    let A_t := mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n ⟨sk, pk, List.ofFn fallback⟩)
          ((P.finitePKE n).encDet pk mStar rStar).val))
      (mlkemToFoWordAdversary P H hkLen seedLen keyLen A n
        (Encryption.encKEMChallenge (pk, if b = true then List.ofFn kRand else List.ofFn kReal,
          ((P.finitePKE n).encDet pk mStar rStar).val)))).run
      (foCacheRep P keyLen n ⟨[(mStar, rStar)],
        [((false, mStar, (P.finitePKE n).encDet pk mStar rStar), kReal)]⟩))).bind
      (fun p => _root_.PMF.pure p.1) =
    (ProbComp.eval A_t.coins).bind fun ω =>
    (secGTable (P.finitePKE n) S.sampleKey).bind fun gAux =>
    (secJTable S.sampleKey).bind fun jTbl =>
    (pi (Function.update (fun _ : BitString (P.msgLen n) => ProbComp.eval S.pke.sampleCoins)
      mStar (_root_.PMF.pure rStar))).bind fun G_fo =>
    (pi (Function.update (fun _ : Bool × BitString (P.msgLen n) × P.Ciphertext n =>
      ProbComp.eval S.sampleKey) (false, mStar, (P.finitePKE n).encDet pk mStar rStar)
      (_root_.PMF.pure kReal))).bind fun H_fo =>
      OracleComp.interpret (S.eagerHandler G_fo H_fo ⟨sk, pk, fallback⟩
          ((P.finitePKE n).encDet pk mStar rStar))
        (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
          (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar, if b then kRand else kReal⟩)) := by
  intro S H_typed A_t
  have hite : (if b = true then List.ofFn kRand else List.ofFn kReal) =
      List.ofFn (if b = true then kRand else kReal) := by cases b <;> rfl
  let cStar := (P.finitePKE n).encDet pk mStar rStar
  let kCh := if b = true then kRand else kReal
  let ch := Encryption.encKEMChallenge (pk, List.ofFn kCh, cStar.val)
  let dkWord : ImplicitSK (List Bool) (List Bool) (List Bool) := ⟨sk, pk, List.ofFn fallback⟩
  have hflat : (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
      (mlkemToFoWordAdversary P H hkLen seedLen keyLen A n ch)).run
      (foCacheRep P keyLen n ⟨[(mStar, rStar)], [((false, mStar, cStar), kReal)]⟩))).map Prod.fst =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval do
          let ((out, s1'), s2') ← (OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
            (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) q st.1)).run st.2
          return (out, (s1', s2')))
        (A n ch)
        (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n)
          ({ gCache := [], jCache := [] },
            ⟨[(mStar, rStar)], [((false, mStar, cStar), kReal)]⟩))).map Prod.fst := by
    have hr := run_interpret_mlkemToFoWord
      (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch))
      (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val)
      (A n ch) ([], [])
      (foCacheRep P keyLen n ⟨[(mStar, rStar)], [((false, mStar, cStar), kReal)]⟩)
    simp only [mlkemToFoWordAdversary, OracleComp.interpret_bind, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.map,
      pmf_norm, Function.comp_def] at hr ⊢
    exact hr
  have hct : cStar.val = P.encDet n pk (List.ofFn mStar) (List.ofFn rStar) :=
    WordPKE.toCiphertext_val (hfit' _ _ (by simp) (by simp))
  have hrep := hreplay pk cStar kCh
    (by rw [hct]; exact mem_support_mlkemChallengeWords P keyLen hkeys mStar rStar _)
    (Prod.map (mlkemCacheRep P hkLen seedLen keyLen n) (foCacheRep P keyLen n))
    (mlkemToFoLazyHandler P hkLen seedLen keyLen n H_typed pk ⟨sk, pk, fallback⟩ cStar)
    (fun q st => do
      let ((out, s1'), s2') ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (P.ccaWordOracle keyLen n (P.decapsNotBot keyLen n dkWord) cStar.val))
        (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch) q st.1)).run st.2
      return (out, (s1', s2')))
    (fun op w => represents_mlkemToFoWordComposed P H hkLen seedLen keyLen n pk
      ⟨sk, pk, fallback⟩ hfit' rfl (hHlen n pk) cStar kCh op w)
    ({ gCache := [], jCache := [] }, ⟨[(mStar, rStar)], [((false, mStar, cStar), kReal)]⟩)
  rw [mlkemToFoLazyHandler] at hrep
  change (_root_.PMF.map Prod.fst _ = _)
  rw [hite, hflat, hrep, _root_.PMF.map_bind]
  congr 1 with ω : 1
  rw [_root_.PMF.map_comp]
  exact eval_mlkemToFoLazy_eq_eager S H_typed pk ⟨sk, pk, fallback⟩ cStar mStar rStar kReal
    (A_t.run ω ⟨pk, cStar, kCh⟩)

private theorem eval_romIndCcaGameWord_mlkemToFo_eq {P : WordPKE} {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} (hfit : P.CiphertextFits)
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) {n : ℕ} [Fintype (P.Ciphertext n)]
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (P.romIndCcaGameWord keyLen (mlkemToFoWordAdversary P H hkLen seedLen keyLen A)
        b n) =
      ProbComp.eval ((mlkemToFoAdversary (P.finitePKE n).encDet (P.finitePKE n).sampleCoins
        (ProbComp.uniform (BitString (keyLen n))) (fun pk => BitString.ofList (hkLen n) (H n pk))
        (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n)).play
        (P.finiteScheme keyLen n).roIndCcaGame b) := by
  let S := P.finiteScheme keyLen n
  let H_typed (pk : List Bool) : BitString (hkLen n) := BitString.ofList _ (H n pk)
  let A_t := mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n
  rw [eval_play_mlkemToFo_eq_eager machine c d keyC keyD b]
  simp only [WordPKE.romIndCcaGameWord, WordPKE.romIndCcaExperimentWord, WordPKE.keyGenNotBot,
    Scheme.keyGenNotBot, WordPKE.scheme, WordPKE.finitePKE,
    BitString.eval_sampleList, uniformList_eq_map_ofFn, ProbComp.eval_bind, ProbComp.eval_pure,
    pmf_norm, Function.comp_def]
  rw [PMF.bind_comm (ProbComp.eval A_t.coins)]
  apply PMF.bind_congr_on_support
  rintro ⟨pk, sk⟩ hkeys
  have hfit' := hfit n pk sk hkeys
  simp only [eval_encapsWord_fo_eq P keyLen n pk hfit', pmf_norm]
  simp_rw [eval_run_mlkemToFoWord_eq hHlen machine c d keyC keyD hreplay b hkeys hfit']
  pmf_hoist (ProbComp.eval A_t.coins)
  congr 1 with ω : 1
  congr 1 with fallback : 1
  let dk : ImplicitSK (List Bool) (List Bool) (BitString (P.msgLen n)) := ⟨sk, pk, fallback⟩
  pmf_hoist (secGTable (P.finitePKE n) S.sampleKey)
  congr 1 with gAux : 1
  pmf_hoist (secJTable S.sampleKey)
  congr 1 with jTbl : 1
  dsimp only [S, WordPKE.finiteScheme]
  pmf_hoist (ProbComp.eval (ProbComp.uniform (BitString (P.msgLen n))))
  congr 1 with mStar : 1
  have hpiH (rStar : BitString (P.coinLen n)) :
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind (fun kReal =>
        (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
        (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
          (_root_.PMF.pure rStar))).bind fun G_fo =>
        (pi (Function.update (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
          (false, mStar, (P.finitePKE n).encDet pk mStar rStar)
          (_root_.PMF.pure kReal))).bind fun H_fo =>
          OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
            (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
              (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                if b then kRand else kReal⟩))) =
      (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
          (_root_.PMF.pure rStar))).bind fun G_fo =>
        (S.keyTable (Bool × BitString (P.msgLen n) × P.Ciphertext n)).bind fun H_fo =>
        (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
          OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
            (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
              (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                if b then kRand else
                  H_fo (false, mStar, (P.finitePKE n).encDet pk mStar rStar)⟩)) := by
    pmf_hoist (pi (Function.update (fun _ => ProbComp.eval (P.finitePKE n).sampleCoins) mStar
      (_root_.PMF.pure rStar)))
    congr 1 with G_fo : 1
    conv_lhs =>
      enter [2, kReal]
      rw [PMF.bind_comm]
    exact bind_pi_update (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
      (false, mStar, (P.finitePKE n).encDet pk mStar rStar) fun kReal H_fo =>
        (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kRand =>
          OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
            (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
              (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
                if b then kRand else kReal⟩))
  dsimp only [S, WordPKE.finiteScheme, dk] at hpiH ⊢
  rw [congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))))
    (funext hpiH)]
  exact bind_pi_update (fun _ => ProbComp.eval S.pke.sampleCoins) mStar fun rStar G_fo =>
    (S.keyTable (Bool × BitString (P.msgLen n) × P.Ciphertext n)).bind fun H_fo =>
    (ProbComp.eval S.sampleKey).bind fun kRand =>
      OracleComp.interpret (S.eagerHandler G_fo H_fo dk ((P.finitePKE n).encDet pk mStar rStar))
        (OracleComp.interpret (mlkemToFoHandler (P.finitePKE n).encDet H_typed gAux jTbl pk)
          (A_t.run ω ⟨pk, (P.finitePKE n).encDet pk mStar rStar,
            if b then kRand else H_fo (false, mStar, (P.finitePKE n).encDet pk mStar rStar)⟩))

private theorem mlkem_advantage_word_le {P : WordPKE} {H : ℕ → List Bool → List Bool}
    {hkLen seedLen keyLen : ℕ → ℕ} (hfit : P.CiphertextFits)
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) (n : ℕ) [Finite (P.Ciphertext n)]
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) :
    ((Game.advantage
        (ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A false n))
        (ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A true n)) : ℝ≥0) : ℝ) ≤
      (((Game.advantage
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n)) +
        2 * (savedCoinBudget c d keyC keyD n : ℝ≥0) * ((2 : ℝ≥0) ^ seedLen n)⁻¹ +
        2 * (savedCoinBudget c d keyC keyD n : ℝ≥0) * ((2 : ℝ≥0) ^ P.msgLen n)⁻¹ : ℝ≥0) : ℝ)) := by
  let : Fintype (P.Ciphertext n) := Fintype.ofFinite _
  have hq_t := mlkemSavedCoinAdversary_queryBounds P hkLen seedLen keyLen machine c d keyC keyD n
  have hAdv := mlkemTransform_indCcaRomAdvantage_le_fo (P.finitePKE n)
    (ProbComp.uniform (BitString (P.msgLen n))) (ProbComp.uniform (BitString (seedLen n)))
    (ProbComp.uniform (BitString (keyLen n)))
    (fun pk => BitString.ofList (hkLen n) (H n pk))
    (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n) hq_t
    (pMsg := ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) (fun m => by
      simp [ProbComp.eval_uniform, Fintype.card_pi, Fintype.card_bool])
    (pSeed := ((2 : ℝ≥0) ^ seedLen n)⁻¹) (fun z => by
      simp [ProbComp.eval_uniform, Fintype.card_pi, Fintype.card_bool])
  have hscheme : P.finiteScheme keyLen n =
      ⟨P.finitePKE n, ProbComp.uniform (BitString (P.msgLen n)),
        ProbComp.uniform (BitString (keyLen n))⟩ := rfl
  dsimp only [mlkemIndCcaRomAdvantage, Scheme.indCcaRomAdvantage, Experiment.advantage] at hAdv
  rw [← hscheme] at hAdv
  rw [← eval_mlkemRomIndCcaGameWord_eq hfit hHlen machine c d keyC keyD hreplay false,
    ← eval_mlkemRomIndCcaGameWord_eq hfit hHlen machine c d keyC keyD hreplay true,
    ← eval_romIndCcaGameWord_mlkemToFo_eq hfit hHlen machine c d keyC keyD hreplay false,
    ← eval_romIndCcaGameWord_mlkemToFo_eq hfit hHlen machine c d keyC keyD hreplay true] at hAdv
  push_cast
  exact hAdv

/-- **Word-level ROM IND-CCA2 security of `MLKEMTransform`** from any `WordPKE.INDCPA` family
(`[HofheinzHoevelmannsKiltz2017]` §3, `[NISTFIPS203]` §6–§7). -/
theorem mlkem_rom_indcca2_of_indCPA {P : WordPKE} (hcpa : P.INDCPA) (hP : P.IsEfficient)
    (hfit : P.CiphertextFits) {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n)
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {δ : ℕ → ℝ≥0} (hδ : P.DeltaCorrect δ) (hδneg : Negligible δ)
    (hmsgNeg : Negligible fun n => ((2 : ℝ≥0) ^ P.msgLen n)⁻¹)
    (hseedNeg : Negligible fun n => ((2 : ℝ≥0) ^ seedLen n)⁻¹) :
    MLKEMROMINDCCA P H hkLen seedLen keyLen := by
  intro A hA
  obtain ⟨k, Control, _, machine, c, d, keyC, keyD, hreplay⟩ :=
    exists_mlkemSavedCoins hP hkeyLen hkLen seedLen hA
  have hfoNeg : Negligible (fun n => Game.advantage
      (ProbComp.eval (P.romIndCcaGameWord keyLen
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
      (ProbComp.eval (P.romIndCcaGameWord keyLen
        (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n))) :=
    (WordPKE.INDCPA.romINDCCA hcpa hP hkeyLen hfit hδ hδneg hmsgNeg)
      (mlkemToFoWordAdversary P H hkLen seedLen keyLen A)
      (isOraclePPT_mlkemToFoWordAdversary hP hH hhk hseed hkeyLen hA)
  let q := savedCoinBudget c d keyC keyD
  have hqPoly : PolynomiallyBounded q := polynomiallyBounded_savedCoinBudget c d keyC keyD
  have hbound : Negligible fun n =>
      (Game.advantage
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) false n))
        (ProbComp.eval (P.romIndCcaGameWord keyLen
          (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) true n)) +
        2 * (q n : ℝ≥0) * ((2 : ℝ≥0) ^ seedLen n)⁻¹ +
        2 * (q n : ℝ≥0) * ((2 : ℝ≥0) ^ P.msgLen n)⁻¹) := by
    negligible
  negligible using fun n =>
    @mlkem_advantage_word_le P H hkLen seedLen keyLen hfit hHlen n inferInstance
      A k Control machine c d keyC keyD (hreplay n)

/-- **Asymptotic FIPS 203 ML-KEM ROM IND-CCA2 security from Decision Module-LWE**: for any
polynomial-time K-PKE parameter family `P` satisfying the two Decision Module-LWE assumptions,
exponential message/seed space, and linear-exponent Hoeffding failure budgets, the word-level
`MLKEMTransform` family over `kpke P` is ROM IND-CCA2 secure. -/
theorem mlkem_rom_indcca2_of_moduleLWE {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams)
    (hkey : DecisionModuleLWEWith (fun κ => (P κ).k) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁))
    (hct : DecisionModuleLWEWith (fun κ => (P κ).k + 1) (fun κ => (P κ).k) (fun κ => (P κ).n)
      (fun κ => (P κ).q) (fun κ => cbdLaw (P κ).k (P κ).n (P κ).q (P κ).η₁)
      (fun κ => cbdLaw ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
    {B : ℕ → ℕ} {B₁ B₂ : ℕ → ℝ}
    (hB : ∀ κ, 4 * B κ + 2 < (P κ).q)
    (hsum : ∀ κ, B₁ κ + B₂ κ + (P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).dv + 1)) ≤ B κ)
    (hB₁ : ∀ κ, 0 < B₁ κ) (hB₂ : ∀ κ, 0 < B₂ κ)
    (htail1 : ∀ κ, (P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ≠ 0 →
      (κ : ℝ) ≤ B₁ κ ^ 2 / ((P κ).k * (P κ).n * (P κ).η₁ * (P κ).η₁ ^ 2))
    (htail2 : ∀ κ,
      (P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ≠ 0 →
      (κ : ℝ) ≤ B₂ κ ^ 2 /
        ((P κ).k * (P κ).n * (P κ).η₁ * ((P κ).η₂ + roundDiv (P κ).q (2 ^ ((P κ).du + 1))) ^ 2))
    {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ} (hHlen : ∀ n pk, (H n pk).length = hkLen n)
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hmsgNeg : Negligible fun κ => ((2 : ℝ≥0) ^ (P κ).n)⁻¹)
    (hseedNeg : Negligible fun κ => ((2 : ℝ≥0) ^ seedLen κ)⁻¹) :
    MLKEMROMINDCCA (kpke P) H hkLen seedLen keyLen :=
  have ⟨hδ, hδneg⟩ := mlkem_family_deltaCorrect_negligible hP hB hsum hB₁ hB₂ htail1 htail2
  mlkem_rom_indcca2_of_indCPA (indCPA_kpkeIdealCoins_of_decisionModuleLWEWith hP hkey hct)
    (kpke_isEfficient hP) (kpke_ciphertextFits P) hH hHlen hhk hseed hkeyLen hδ hδneg
    hmsgNeg hseedNeg

private theorem standard_params_neZero_q {P : Params} (h : P.IsStandard) : NeZero P.q :=
  ⟨by rcases h with rfl | rfl | rfl <;> decide⟩

private theorem standard_params_budget {P : Params} (h : P.IsStandard) :
    4 * 831 + 2 < P.q ∧
      (310 : ℝ) + 415 + P.η₂ + roundDiv P.q (2 ^ (P.dv + 1)) ≤ 831 := by
  rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024, roundDiv]

/-- Non-vacuity of the FIPS 203 failure bound: for `mlkem512`, `mlkem768`, and `mlkem1024` at
thresholds `(B₁, B₂) = (310, 415)`, the certified failure bound `mlkemDeltaBound P 310 415` is
strictly below `1`. -/
theorem standard_params_deltaBound_lt_one {P : Params} (h : P.IsStandard) :
    mlkemDeltaBound P 310 415 < 1 := by
  have hexp_ge : (1024 : ℝ) < Real.exp ((139 : ℝ) / 20) := by
    have hpow : (1024 : ℝ) <
        ∑ i ∈ Finset.range 14, ((139 : ℝ) / 20) ^ i / (Nat.factorial i : ℝ) := by
      norm_num [Finset.sum_range_succ]
    exact hpow.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hexp_inv {x : ℝ} (hx : (139 : ℝ) / 20 ≤ x) : Real.exp (-x) < (1024 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by positivity) (hexp_ge.trans_le (Real.exp_le_exp.mpr hx))
  have hx1 : (139 : ℝ) / 20 ≤
      (310 : ℝ) ^ 2 / ((P.k : ℝ) * P.n * P.η₁ * (P.η₁ : ℝ) ^ 2) := by
    rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024]
  have hx2 : (139 : ℝ) / 20 ≤
      (415 : ℝ) ^ 2 / ((P.k : ℝ) * P.n * P.η₁ *
        ((P.η₂ : ℝ) + roundDiv P.q (2 ^ (P.du + 1))) ^ 2) := by
    rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024, roundDiv]
  have hne1 : P.k * P.n * P.η₁ * P.η₁ ≠ 0 := by
    rcases h with rfl | rfl | rfl <;> decide
  have hne2 : P.k * P.n * P.η₁ * (P.η₂ + roundDiv P.q (2 ^ (P.du + 1))) ≠ 0 := by
    rcases h with rfl | rfl | rfl <;> norm_num [mlkem512, mlkem768, mlkem1024, roundDiv]
  have hn : P.n = 256 := h.bounds.1
  dsimp only [mlkemDeltaBound, cbdInnerTail]
  simp only [hne1, ↓reduceIte, hne2]
  rw [hn]
  push_cast
  have ht1 : Real.exp (-(310 : ℝ) ^ 2 / ((P.k : ℝ) * 256 * P.η₁ * (P.η₁ : ℝ) ^ 2)) <
      (1024 : ℝ)⁻¹ := by
    rw [neg_div]
    exact hexp_inv (by simpa [hn] using hx1)
  have ht2 : Real.exp (-(415 : ℝ) ^ 2 /
      ((P.k : ℝ) * 256 * P.η₁ * ((P.η₂ : ℝ) + roundDiv P.q (2 ^ (P.du + 1))) ^ 2)) <
      (1024 : ℝ)⁻¹ := by
    rw [neg_div]
    exact hexp_inv (by simpa [hn] using hx2)
  linarith

/-- **Non-vacuous concrete FIPS 203 instantiation**: for every approved parameter set `P`
(`mlkem512`, `mlkem768`, `mlkem1024`), `mlkem_concrete_indcca2_le` yields an explicit Module-LWE
ROM IND-CCA2 bound with certified decryption-failure bound `mlkemDeltaBound P 310 415 < 1`. -/
theorem mlkem_standard_indcca2_le {P : Params} (h : P.IsStandard)
    (H : PublicKey P → Fin 256 → Bool)
    (A : MLKEMRandomizedROAdversary (PublicKey P) (Fin P.n → Bool) (Coins P)
      (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext P) (Fin 256 → Bool))
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ) :
    haveI : NeZero P.q := ⟨by rcases h with rfl | rfl | rfl <;> decide⟩
    let pke := toExplicitCoinPKE P
    let S : Scheme (PublicKey P) (SecretKey P) (Fin P.n → Bool) (Coins P)
      (Ciphertext P) (Fin 256 → Bool) :=
      ⟨pke, ProbComp.uniform (Fin P.n → Bool), ProbComp.uniform (Fin 256 → Bool)⟩
    let cred := S.romCpaReduction (mlkemToFoAdversary pke.encDet pke.sampleCoins
      (ProbComp.uniform (Fin 256 → Bool)) H A)
    (mlkemIndCcaRomAdvantage pke (ProbComp.uniform (Fin P.n → Bool))
        (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H A : ℝ) ≤
      2 * ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P cred false) : ℝ) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P cred false) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)) (mlweKeyReduction P cred true) +
        ModuleLWE.advantage (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
          (ProbComp.eval (sampleVecCBD (P.k + 1) P.n P.q P.η₂)) (mlweReduction P cred true)) +
        2 * (qJ : ℝ) / 2 ^ 256 + 4 * (qG : ℝ) / 2 ^ 256 +
        2 * ((2 * qG + 1 : ℕ) : ℝ) * mlkemDeltaBound P 310 415 ∧
      mlkemDeltaBound P 310 415 < 1 := by
  have : NeZero P.q := standard_params_neZero_q h
  have ⟨hB, hsum⟩ := standard_params_budget h
  have hmain := mlkem_concrete_indcca2_le P H A hq hB hsum (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ P.n = 2 ^ 256 by rw [h.bounds.1]] at hmain
  exact ⟨hmain, standard_params_deltaBound_lt_one h⟩

end Cslib.Crypto.MLKEM
