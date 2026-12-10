/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot -- shake: keep
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Challenge
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Fallback
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Lazy
import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.NotBot.Pushforward
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.RandomOracle.Represented
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ML-KEM (`MLKEMTransform`) Concrete ROM IND-CCA2 Security

This module proves concrete ROM IND-CCA2 security directly for `MLKEMTransform`
([NISTFIPS203], [HofheinzHoevelmannsKiltz2017]), where `(K, r) = G(m, H(pk))` and implicit rejection
uses `J(z, c)`, bridging faithfully through `FujisakiOkamoto.NotBot` and
`CslibFrontier.Crypto.Protocols.KEM.MLKEM.Failure` to derive `mlkem_concrete_indcca2_le`.

## Main definitions

* `Cslib.Crypto.MLKEM.MLKEMROQuery`, `Cslib.Crypto.MLKEM.MLKEMROResp`,
  `Cslib.Crypto.MLKEM.MLKEMROQuery.dispatch`: query interface `(G, J, decaps)` with challenge
  puncturing at `cStar`.
* `Cslib.Crypto.MLKEM.MLKEMROAdversary`, `Cslib.Crypto.MLKEM.MLKEMRandomizedROAdversary`,
  `Cslib.Crypto.MLKEM.MLKEMROQueryBounds`,
  `Cslib.Crypto.MLKEM.MLKEMRandomizedROAdversary.QueryBounds`: ROM IND-CCA2 adversaries and
  separate `(qG, qJ)` query budgets.
* `Cslib.Crypto.MLKEM.mlkemRoHandler`, `Cslib.Crypto.MLKEM.mlkemRoIndCcaGame`,
  `Cslib.Crypto.MLKEM.mlkemIndCcaRomAdvantage`: lazy executable ROM IND-CCA2 game and advantage
  for `MLKEMTransform`.
* `Cslib.Crypto.MLKEM.mlkemToFoHandler`, `Cslib.Crypto.MLKEM.mlkemToFoAdversary`: typed
  simulation reducing `MLKEMTransform` ROM IND-CCA2 to `FO-notbot`.

## Main results

* `Cslib.Crypto.MLKEM.mlkemTransform_indCcaRomAdvantage_le`: concrete ROM IND-CCA2 bound for
  `MLKEMTransform` from two-stage IND-CPA (`Scheme.romCpaReduction`) and `pke.DeltaCorrect δ`.
* `Cslib.Crypto.MLKEM.mlkemTransform_indCcaRomAdvantage_le_fo`: one-hop ROM IND-CCA2 reduction
  from `MLKEMTransform` to `FO-notbot`.
* `Cslib.Crypto.MLKEM.mlkem_concrete_indcca2_le`: concrete ROM IND-CCA2 bound for FIPS 203 ML-KEM
  from Module-LWE and CBD Hoeffding failure bounds.
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM
open scoped ENNReal NNReal Matrix

namespace Cslib.Crypto.MLKEM

/-- Oracle queries for the ROM IND-CCA2 experiment of `MLKEMTransform`: key/coin derivation
`G(m, H(pk))`, implicit rejection `J(z, c)`, and punctured decapsulation. -/
inductive MLKEMROQuery (M Hk Z CT : Type) where
  /-- Key and coin derivation query `G(m, H(pk))`. -/
  | G (x : M × Hk)
  /-- Implicit-rejection key query `J(z, c)`. -/
  | J (x : Z × CT)
  /-- Challenge-punctured decapsulation query `decaps(c)`. -/
  | decaps (c : CT)

/-- Response type family for `MLKEMROQuery`. -/
abbrev MLKEMROResp {M Hk Z CT : Type} (R K : Type) : MLKEMROQuery M Hk Z CT → Type
  | .G _ => K × R
  | .J _ => K
  | .decaps _ => Option K

/-- Oracle dispatcher for `MLKEMROQuery` with challenge puncturing at `cStar`. -/
@[expose] def MLKEMROQuery.dispatch {CT : Type} [DecidableEq CT] {m : Type → Type} [Monad m]
    {M Hk Z R K : Type} (G : M × Hk → m (K × R)) (J : Z × CT → m K)
    (decaps : CT → m (Option K)) (cStar : CT) :
    (q : MLKEMROQuery M Hk Z CT) → m (MLKEMROResp R K q)
  | .G x => G x
  | .J x => J x
  | .decaps c => if c = cStar then pure none else decaps c

/-- Deterministic oracle adversary in the `MLKEMTransform` ROM IND-CCA2 game. -/
abbrev MLKEMROAdversary (PK M R Hk Z CT K : Type) : Type :=
  KEM.Challenge PK CT K →
    OracleComp (MLKEMROResp (M := M) (Hk := Hk) (Z := Z) (CT := CT) R K) Bool

/-- Randomized oracle adversary in the `MLKEMTransform` ROM IND-CCA2 game. -/
structure MLKEMRandomizedROAdversary (PK M R Hk Z CT K : Type) where
  /-- Internal coin type of the adversary. -/
  Coins : Type
  /-- Distribution from which the adversary's coins are sampled. -/
  coins : ProbComp Coins
  /-- Oracle adversary parameterized by its sampled random coins. -/
  run : Coins → MLKEMROAdversary PK M R Hk Z CT K

/-- Play a two-world game by sampling the adversary's coins first. -/
@[expose] noncomputable def MLKEMRandomizedROAdversary.play {PK M R Hk Z CT K : Type}
    (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K)
    (game : MLKEMROAdversary PK M R Hk Z CT K → Bool → ProbComp Bool) (b : Bool) :
    ProbComp Bool := do
  let ω ← A.coins
  game (A.run ω) b

/-- Query bounds `(qG, qJ)` on `G` and `J` calls (decapsulation calls are unbounded). -/
@[expose] def MLKEMROQueryBounds {PK M R Hk Z CT K : Type}
    (A : MLKEMROAdversary PK M R Hk Z CT K) (qG qJ : ℕ) : Prop :=
  ∀ ch,
    OracleComp.IsCostBounded
      (fun (q : MLKEMROQuery M Hk Z CT) => match q with | .G _ => 1 | _ => 0) (A ch) qG ∧
    OracleComp.IsCostBounded
      (fun (q : MLKEMROQuery M Hk Z CT) => match q with | .J _ => 1 | _ => 0) (A ch) qJ

/-- Coin-uniform query bounds `(qG, qJ)` for a randomized adversary. -/
@[expose] def MLKEMRandomizedROAdversary.QueryBounds {PK M R Hk Z CT K : Type}
    (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) (qG qJ : ℕ) : Prop :=
  ∀ ω, MLKEMROQueryBounds (A.run ω) qG qJ

/-- Lazy caches for `G` and `J` in the `MLKEMTransform` ROM IND-CCA2 game. -/
structure MLKEMROCache (M R Hk Z CT K : Type) where
  /-- Association list caching random-oracle outputs of `G`. -/
  gCache : List ((M × Hk) × (K × R)) := []
  /-- Association list caching random-oracle outputs of `J`. -/
  jCache : List ((Z × CT) × K) := []

/-- Random-oracle interface `(G, J)` for `MLKEMTransform`. -/
abbrev MLKEMROSpec (M R Hk Z CT K : Type) :=
  (fun _ : M × Hk => K × R) ⊕ₒ (fun _ : Z × CT => K)

/-- Monadic implicit-rejection decapsulation program making oracle calls to `(G, J)`. -/
@[expose] def mlkemDecapsM {PK SK M R Hk Z CT K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (c : CT) :
    OracleComp (MLKEMROSpec M R Hk Z CT K) (Option K) :=
  match pke.dec dk.sk c with
  | none => some <$> OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inr (dk.seed, c))
  | some m' => do
    let derived ← OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inl (m', dk.pkHash))
    if pke.encDet dk.pk m' derived.2 = c then return some derived.1
    else some <$> OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (.inr (dk.seed, c))

/-- Stateful lazy random-oracle and challenge-punctured decapsulation handler for
`mlkemRoIndCcaGame`. -/
@[expose] def mlkemRoHandler {PK SK M R Hk Z CT K : Type} [DecidableEq M] [DecidableEq Hk]
    [DecidableEq Z] [DecidableEq CT] (pke : ExplicitCoinPKE PK SK M R CT)
    (sampleKey : ProbComp K) (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (cStar : CT)
    (q : MLKEMROQuery M Hk Z CT) :
    StateT (MLKEMROCache M R Hk Z CT K) ProbComp (MLKEMROResp R K q) :=
  let gOracle : M × Hk → StateT (MLKEMROCache M R Hk Z CT K) ProbComp (K × R) := fun x st => do
    let (kr, g') ← (Cslib.memoize (fun _ =>
      Prod.mk <$> sampleKey <*> pke.sampleCoins) x).run st.gCache
    return (kr, { st with gCache := g' })
  let jOracle : Z × CT → StateT (MLKEMROCache M R Hk Z CT K) ProbComp K := fun x st => do
    let (k, j') ← (Cslib.memoize (fun _ => sampleKey) x).run st.jCache
    return (k, { st with jCache := j' })
  match q with
  | .G x => gOracle x
  | .J x => jOracle x
  | .decaps c =>
    if c = cStar then pure none
    else OracleComp.interpret (OracleComp.sumHandler gOracle jOracle) (mlkemDecapsM pke dk c)

/-- **Lazy executable ROM IND-CCA2 game for `MLKEMTransform`**: calls `MLKEMTransform.keyGenWith`,
models `(K*, r*) = G(m*, H(pk))`, and answers decapsulation faithfully via
`MLKEMTransform.decapsWith`. -/
@[expose] def mlkemRoIndCcaGame {PK SK M R Hk Z CT K : Type} [DecidableEq M] [DecidableEq Hk]
    [DecidableEq Z] [DecidableEq CT] (pke : ExplicitCoinPKE PK SK M R CT)
    (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) : ProbComp Bool := do
  let (pk, dk) ← MLKEMTransform.keyGenWith pke sampleSeed H
  let mStar ← sampleMsg
  let rStar ← pke.sampleCoins
  let kReal ← sampleKey
  let kRand ← sampleKey
  let cStar := pke.encDet pk mStar rStar
  let st₀ : MLKEMROCache M R Hk Z CT K :=
    { gCache := [((mStar, H pk), (kReal, rStar))], jCache := [] }
  let (guess, _) ←
    (OracleComp.interpret (mlkemRoHandler pke sampleKey dk cStar) (A ⟨pk, cStar,
      if b then kRand else kReal⟩)).run st₀
  return guess

/-- **ROM IND-CCA2 advantage for `MLKEMTransform`**. -/
@[expose] noncomputable def mlkemIndCcaRomAdvantage {PK SK M R Hk Z CT K : Type}
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) :
    ℝ≥0 :=
  Experiment.advantage
    (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) false)
    (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) true)

/-- Product distribution of the full `G : M × Hk → K × R` function table. -/
@[expose] noncomputable def mlkemGTable {PK SK M R Hk CT K : Type}
    [Fintype M] [Fintype Hk] [Finite R] [Finite K]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K) :
    PMF (M × Hk → K × R) :=
  pi fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)

/-- Product distribution of the full `J : Z × CT → K` function table. -/
@[expose] noncomputable def mlkemJTable {Z CT K : Type} [Fintype Z] [Fintype CT] [Finite K]
    (sampleKey : ProbComp K) : PMF (Z × CT → K) :=
  pi fun _ => ProbComp.eval sampleKey

private noncomputable def mlkemEagerHandler {PK SK M R Hk Z CT K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (G : M × Hk → K × R) (J : Z × CT → K)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (cStar : CT) (q : MLKEMROQuery M Hk Z CT) :
    PMF (MLKEMROResp R K q) :=
  MLKEMROQuery.dispatch (PMF.pure ∘ G) (PMF.pure ∘ J)
    (fun c => PMF.pure (some (MLKEMTransform.decapsWith pke G J dk c))) cStar q

private noncomputable def mlkemEagerIndCcaGame {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) :
    Game := do
  let (pk, dk) ← ProbComp.eval (MLKEMTransform.keyGenWith pke sampleSeed H)
  let G ← mlkemGTable pke sampleKey
  let J ← mlkemJTable sampleKey
  let (cStar, kReal) ← ProbComp.eval (MLKEMTransform.encapsWith pke sampleMsg G H pk)
  let kRand ← ProbComp.eval sampleKey
  OracleComp.interpret (mlkemEagerHandler pke G J dk cStar)
    (A ⟨pk, cStar, if b then kRand else kReal⟩)

private theorem interpret_mlkemDecapsM {PK SK M R Hk Z CT K : Type} [DecidableEq CT]
    {n : Type → Type} [Monad n] [LawfulMonad n]
    (oracle : (q : (M × Hk) ⊕ (Z × CT)) → n (MLKEMROSpec M R Hk Z CT K q))
    (pke : ExplicitCoinPKE PK SK M R CT) (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (c : CT) :
    OracleComp.interpret oracle (mlkemDecapsM pke dk c) =
      (match pke.dec dk.sk c with
      | none => some <$> oracle (.inr (dk.seed, c))
      | some m' => do
        let derived ← oracle (.inl (m', dk.pkHash))
        if pke.encDet dk.pk m' derived.2 = c then return some derived.1
        else some <$> oracle (.inr (dk.seed, c))) := by
  unfold mlkemDecapsM
  cases pke.dec dk.sk c
  · simp
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_query]
    exact congrArg _ (funext fun _ => by split_ifs <;> simp)

private theorem mlkemDecapsM_eager_eq {PK SK M R Hk Z CT K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (G : M × Hk → K × R) (J : Z × CT → K)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (c : CT) :
    OracleComp.interpret (OracleComp.sumHandler (fun x => PMF.pure (G x))
        (fun x => PMF.pure (J x))) (mlkemDecapsM pke dk c) =
      _root_.PMF.pure (some (MLKEMTransform.decapsWith pke G J dk c)) := by
  rw [interpret_mlkemDecapsM]
  simp only [MLKEMTransform.decapsWith, decT_eq, encT, monad_pure_eq_pure, monad_bind_eq_bind]
  cases hdec : pke.dec dk.sk c with
  | none => simp [Functor.map]
  | some m' =>
    simp only [_root_.PMF.pure_bind]
    split_ifs with henc <;> simp [Functor.map, henc]

private abbrev mlkemRoTables {M R Hk Z CT K : Type} [DecidableEq M] [DecidableEq Hk]
    [DecidableEq Z] [DecidableEq CT] (st : MLKEMROCache M R Hk Z CT K) :
    RandomOracle.Cache (MLKEMROSpec M R Hk Z CT K) :=
  RandomOracle.Cache.sum (RandomOracle.ofList st.gCache) (RandomOracle.ofList st.jCache)

private theorem eval_mlkemRoHandler_run_eq {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K) (H : PK → Hk)
    (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (cStar : CT)
    (mStar : M) (rStar : R) (kReal kRand : K) :
    (ProbComp.eval ((OracleComp.interpret (mlkemRoHandler pke sampleKey dk cStar)
      (A ⟨dk.pk, cStar, if b then kRand else kReal⟩)).run
      { gCache := [((mStar, H dk.pk), (kReal, rStar))], jCache := [] })).map Prod.fst =
    (pi (Function.update
      (fun _ : M × Hk => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins))
      (mStar, H dk.pk) (_root_.PMF.pure (kReal, rStar)))).bind fun G =>
      (pi (fun _ : Z × CT => ProbComp.eval sampleKey)).bind fun J =>
        OracleComp.interpret (mlkemEagerHandler pke G J dk cStar)
          (A ⟨dk.pk, cStar, if b then kRand else kReal⟩) := by
  let dG : M × Hk → PMF (K × R) :=
    fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)
  let dJ : Z × CT → PMF K := fun _ => ProbComp.eval sampleKey
  let prog : (q : MLKEMROQuery M Hk Z CT) → OracleComp (MLKEMROSpec M R Hk Z CT K)
      (MLKEMROResp R K q)
    | .G x => OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (Sum.inl x)
    | .J x => OracleComp.query (spec := MLKEMROSpec M R Hk Z CT K) (Sum.inr x)
    | .decaps c => if c = cStar then pure none else mlkemDecapsM pke dk c
  let gO : M × Hk → StateT (MLKEMROCache M R Hk Z CT K) ProbComp (K × R) := fun x st => do
    let (kr, g') ← (Cslib.memoize (fun _ => Prod.mk <$> sampleKey <*> pke.sampleCoins) x).run
      st.gCache
    return (kr, { st with gCache := g' })
  let jO : Z × CT → StateT (MLKEMROCache M R Hk Z CT K) ProbComp K := fun x st => do
    let (k, j') ← (Cslib.memoize (fun _ => sampleKey) x).run st.jCache
    return (k, { st with jCache := j' })
  have hans : ∀ q st, (ProbComp.eval (OracleComp.sumHandler gO jO q st)).map
        (fun z => (z.1, mlkemRoTables z.2)) =
      RandomOracle.answer (OracleComp.sumHandler dG dJ) q (mlkemRoTables st) := by
    rintro (x | x) st
    · rw [mlkemRoTables, RandomOracle.answer_sum_inl]
      exact RandomOracle.eval_zoom_memoize_map MLKEMROCache.gCache
        (fun st c => { st with gCache := c }) (Prod.mk <$> sampleKey <*> pke.sampleCoins) x st
        (fun kr => kr) mlkemRoTables
        (fun c => RandomOracle.Cache.sum c (RandomOracle.ofList st.jCache)) (fun _ => rfl)
    · rw [mlkemRoTables, RandomOracle.answer_sum_inr]
      exact RandomOracle.eval_zoom_memoize_map MLKEMROCache.jCache
        (fun st c => { st with jCache := c }) sampleKey x st (fun k => k) mlkemRoTables
        (fun c => RandomOracle.Cache.sum (RandomOracle.ofList st.gCache) c) (fun _ => rfl)
  have hcomp : OracleComp.interpret (mlkemRoHandler pke sampleKey dk cStar)
        (A ⟨dk.pk, cStar, if b then kRand else kReal⟩) =
      OracleComp.interpret (OracleComp.sumHandler gO jO)
        (OracleComp.interpret prog (A ⟨dk.pk, cStar, if b then kRand else kReal⟩)) := by
    conv_rhs => rw [OracleComp.interpret_interpret]
    congr 1; funext q; cases q with
    | G x | J x => exact (OracleComp.interpret_query _ _).symm
    | decaps c => by_cases hc : c = cStar <;> simp [mlkemRoHandler, prog, hc, gO, jO]
  have hsplit (t : (q : M × Hk ⊕ Z × CT) → MLKEMROSpec M R Hk Z CT K q) :
      (fun q => _root_.PMF.pure (t q)) = OracleComp.sumHandler
        (fun x => _root_.PMF.pure (t (Sum.inl x)))
        (fun x => _root_.PMF.pure (t (Sum.inr x))) := by
    funext q; cases q <;> rfl
  have hnil : pi dJ = RandomOracle.complete dJ (RandomOracle.ofList []) := by
    rw [RandomOracle.ofList_nil]; rfl
  rw [hcomp, RandomOracle.eval_run_interpret_eq_complete_bind _ _ mlkemRoTables hans,
    ← RandomOracle.complete_ofList_singleton (distribution := dG) (mStar, H dk.pk) (kReal, rStar),
    hnil, ← RandomOracle.bind_complete_sum]; dsimp only [mlkemRoTables]
  congr 1 with t : 1; rw [hsplit t]; conv_lhs => rw [OracleComp.interpret_interpret]
  congr 1; funext q; cases q with
  | G x | J x => exact OracleComp.interpret_query _ _
  | decaps c =>
    by_cases hc : c = cStar
    · simp [prog, hc, mlkemEagerHandler, MLKEMROQuery.dispatch]
    · simp only [prog, hc, ↓reduceIte, mlkemEagerHandler, MLKEMROQuery.dispatch]
      exact mlkemDecapsM_eager_eq pke _ _ dk c

private theorem eval_mlkemRoIndCcaGame_eq_eager {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) :
    ProbComp.eval (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H A b) =
      mlkemEagerIndCcaGame pke sampleMsg sampleSeed sampleKey H A b := by
  let dG : M × Hk → PMF (K × R) :=
    fun _ => ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)
  let dJ : Z × CT → PMF K := fun _ => ProbComp.eval sampleKey
  dsimp only [mlkemRoIndCcaGame, mlkemEagerIndCcaGame, MLKEMTransform.keyGenWith,
    MLKEMTransform.encapsWith]
  simp only [pmf_norm]
  congr 1 with ⟨pk, sk⟩ : 1; congr 1 with z : 1
  pmf_hoist (ProbComp.eval sampleMsg); congr 1 with mStar : 1
  have hprod : ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins) =
      (ProbComp.eval sampleKey).bind fun k => (ProbComp.eval pke.sampleCoins).map (k, ·) := by
    simp [Seq.seq, ProbComp.eval_bind, ProbComp.eval_map, _root_.PMF.map]
  have hsw : (ProbComp.eval pke.sampleCoins).bind (fun rStar => (ProbComp.eval sampleKey).bind
        fun kReal => (ProbComp.eval sampleKey).bind fun kRand =>
          (ProbComp.eval ((OracleComp.interpret (mlkemRoHandler pke sampleKey
              ⟨sk, pk, H pk, z⟩ (pke.encDet pk mStar rStar))
            (A ⟨pk, pke.encDet pk mStar rStar, if b then kRand else kReal⟩)).run
            { gCache := [((mStar, H pk), (kReal, rStar))], jCache := [] })).bind fun x =>
            _root_.PMF.pure x.1) =
      (ProbComp.eval (Prod.mk <$> sampleKey <*> pke.sampleCoins)).bind fun kr =>
      (ProbComp.eval sampleKey).bind fun kRand => (ProbComp.eval ((OracleComp.interpret
        (mlkemRoHandler pke sampleKey ⟨sk, pk, H pk, z⟩ (pke.encDet pk mStar kr.2))
        (A ⟨pk, pke.encDet pk mStar kr.2, if b then kRand else kr.1⟩)).run
        { gCache := [((mStar, H pk), kr)], jCache := [] })).map Prod.fst := by
    rw [hprod, _root_.PMF.bind_bind, _root_.PMF.bind_comm]
    congr 1 with rStar : 1; simp [_root_.PMF.map, Function.comp_def]
  change _ = (pi dG).bind fun G => (pi dJ).bind fun J => (ProbComp.eval sampleKey).bind fun kRand =>
    OracleComp.interpret (mlkemEagerHandler pke G J ⟨sk, pk, H pk, z⟩
      (pke.encDet pk mStar (G (mStar, H pk)).2))
      (A ⟨pk, pke.encDet pk mStar (G (mStar, H pk)).2, if b then kRand else (G (mStar, H pk)).1⟩)
  rw [hsw]
  have hhoist (kr : K × R) :
      (ProbComp.eval sampleKey).bind (fun kRand => (ProbComp.eval ((OracleComp.interpret
        (mlkemRoHandler pke sampleKey ⟨sk, pk, H pk, z⟩ (pke.encDet pk mStar kr.2))
        (A ⟨pk, pke.encDet pk mStar kr.2, if b then kRand else kr.1⟩)).run
        { gCache := [((mStar, H pk), kr)], jCache := [] })).map Prod.fst) =
      (pi (Function.update dG (mStar, H pk) (_root_.PMF.pure kr))).bind fun G =>
        (pi dJ).bind fun J => (ProbComp.eval sampleKey).bind fun kRand =>
          OracleComp.interpret (mlkemEagerHandler pke G J ⟨sk, pk, H pk, z⟩
            (pke.encDet pk mStar kr.2))
            (A ⟨pk, pke.encDet pk mStar kr.2, if b then kRand else kr.1⟩) := by
    simp_rw [eval_mlkemRoHandler_run_eq pke sampleKey H A b ⟨sk, pk, H pk, z⟩
      (pke.encDet pk mStar kr.2) mStar kr.2 kr.1]
    pmf_hoist (pi (Function.update dG (mStar, H pk) (_root_.PMF.pure kr)))
    congr 1 with G : 1; pmf_hoist (pi dJ)
  simp_rw [hhoist]
  exact bind_pi_update dG (mStar, H pk) fun kr G =>
    (pi dJ).bind fun J => (ProbComp.eval sampleKey).bind fun kRand =>
      OracleComp.interpret (mlkemEagerHandler pke G J ⟨sk, pk, H pk, z⟩
        (pke.encDet pk mStar kr.2)) (A ⟨pk, pke.encDet pk mStar kr.2, if b then kRand else kr.1⟩)

/-! #### Hop 1: Decoupling `J(dk.seed, c)` to an independent fallback table `Jfb : CT → K` -/

private noncomputable def mlkemEagerFbHandler {PK SK M R Hk Z CT K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
    (pk : PK) (sk : SK) (h : Hk) (cStar : CT) (q : MLKEMROQuery M Hk Z CT) :
    PMF (MLKEMROResp R K q) :=
  MLKEMROQuery.dispatch (PMF.pure ∘ G) (PMF.pure ∘ J)
    (fun c => PMF.pure (some (match decT pke (fun m => (G (m, h)).2) pk sk c with
      | some m' => (G (m', h)).1
      | none => Jfb c)))
    cStar q

private noncomputable def mlkemEagerFbGame {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool) : Game := do
  let (pk, sk) ← ProbComp.eval pke.keyGen
  let G ← mlkemGTable pke sampleKey
  let J ← mlkemJTable sampleKey
  let Jfb ← pi fun _ : CT => ProbComp.eval sampleKey
  let mStar ← ProbComp.eval sampleMsg
  let cStar := pke.encDet pk mStar (G (mStar, H pk)).2
  let kReal := (G (mStar, H pk)).1
  let kRand ← ProbComp.eval sampleKey
  OracleComp.interpret (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) cStar)
    (A ⟨pk, cStar, if b then kRand else kReal⟩)

private theorem mlkem_pi_eq_bind_map_fbTable {Z CT K : Type}
    [DecidableEq Z] [Fintype Z] [Fintype CT] [Finite K]
    (κ : PMF K) (eligible : CT → Bool) (z : Z) :
    pi (fun _ : Z × CT => κ) =
      (pi fun _ : Z × CT => κ).bind fun J =>
        (pi fun _ : CT => κ).map fun Jfb x =>
          if x.1 = z ∧ eligible x.2 then Jfb x.2 else J x := by
  classical
  let bad : Z × CT → Prop := fun x => x.1 = z ∧ eligible x.2
  have hfac : (fun _ : Z × CT => κ) = fun x =>
      (κ.bind fun a => κ.map (a, ·)).map (fun ab => if bad x then ab.2 else ab.1) := by
    funext x; split_ifs
    · simp only [_root_.PMF.map_bind, _root_.PMF.map_comp, Function.comp_def, _root_.PMF.bind_const]
      exact (_root_.PMF.map_id κ).symm
    · simp only [_root_.PMF.map_bind, _root_.PMF.map_comp, Function.comp_def]
      conv_rhs => enter [2, a]; rw [show (fun _ : K => a) = Function.const K a from rfl,
        _root_.PMF.map_const]
      exact (_root_.PMF.bind_pure κ).symm
  have hpair := pi_bind_pair (fun _ : Z × CT => κ) (fun _ _ => κ)
  have hrow := pi_map_comp_injective (fun _ : Z × CT => κ)
    (fun (c c' : CT) h => by simpa using h : Function.Injective fun c : CT => (z, c))
  conv_lhs => rw [hfac, pi_map]
  calc (pi fun _ : Z × CT => κ.bind fun a => κ.map (a, ·)).map
        (fun o x => if bad x then (o x).2 else (o x).1)
      = ((pi fun _ : Z × CT => κ.bind fun a => κ.map (a, ·)).map
          (fun o => (fun x => (o x).1, fun x => (o x).2))).map
          (fun HH x => if bad x then HH.2 x else HH.1 x) := by rw [_root_.PMF.map_comp]; rfl
    _ = _ := by
        rw [hpair, _root_.PMF.map_bind]
        congr 1 with J : 1
        rw [_root_.PMF.map_comp, ← hrow, _root_.PMF.map_comp]
        congr 1 with J₂ : 1
        funext ⟨z', c⟩
        by_cases hx : z' = z ∧ eligible c <;> simp [bad, hx]

private def mlkemLogZ {M Hk Z CT : Type} : MLKEMROQuery M Hk Z CT → List Z → List Z
  | .J x, l => x.1 :: l
  | .G _, l => l
  | .decaps _, l => l

open Classical in
private theorem mlkem_identUntilBad_log {PK SK M R Hk Z CT K : Type}
    [DecidableEq CT] (pke : ExplicitCoinPKE PK SK M R CT) (H : PK → Hk)
    (pk : PK) (sk : SK) (z : Z) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
    (m : M) :
    let c := pke.encDet pk m (G (m, H pk)).2
    let elig : CT → Bool := fun ct =>
      decide (ct ≠ c ∧ decT pke (fun m => (G (m, H pk)).2) pk sk ct = none)
    let J' : Z × CT → K := fun x => if x.1 = z ∧ elig x.2 then Jfb x.2 else J x
    OracleComp.IdenticalUntilBad
      (fun q st => (mlkemEagerHandler pke G J' ⟨sk, pk, H pk, z⟩ c q).map (·, mlkemLogZ q st))
      (fun q st => (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c q).map (·, mlkemLogZ q st))
      (fun st => z ∈ st) := by
  intro c elig J'
  refine ⟨?_, ?_, ?_⟩
  · intro q st _ a st' hst'
    by_cases hbad : ∃ x, q = .J x ∧ x.1 = z
    · obtain ⟨x, rfl, hx⟩ := hbad
      have hz (μ : PMF K) :
          (μ.map (·, mlkemLogZ (MLKEMROQuery.J (M := M) (Hk := Hk) x) st)) (a, st') = 0 :=
        (_root_.PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          hst' (by
            have hst_eq : st' = mlkemLogZ (MLKEMROQuery.J (M := M) (Hk := Hk) x) st :=
              snd_eq_of_mem_support_map_pair hmem
            rw [hst_eq]; simp [mlkemLogZ, hx])
      exact (hz _).trans (hz _).symm
    · have heqH : mlkemEagerHandler pke G J' ⟨sk, pk, H pk, z⟩ c q =
          mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c q := by
        cases q with
        | G _ => rfl
        | J x =>
          have hne : ¬x.1 = z := fun h => hbad ⟨x, rfl, h⟩
          simp [mlkemEagerHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch, J', hne]
        | decaps ct =>
          simp only [mlkemEagerHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch,
            MLKEMTransform.decapsWith]
          by_cases hct : ct = c
          · simp [hct]
          · cases hdec : decT pke (fun m => (G (m, H pk)).2) pk sk ct <;>
              simp [hct, hdec, elig, J']
      rw [heqH]
  · intro q st hst ⟨x, st'⟩ hx
    have hst_eq : st' = mlkemLogZ q st := snd_eq_of_mem_support_map_pair hx
    rw [hst_eq]; cases q <;> simp [mlkemLogZ, hst]
  · intro q st hst ⟨x, st'⟩ hx
    have hst_eq : st' = mlkemLogZ q st := snd_eq_of_mem_support_map_pair hx
    rw [hst_eq]; cases q <;> simp [mlkemLogZ, hst]

open Classical in
private theorem mlkem_eager_pointwise_le {PK SK M R Hk Z CT K : Type}
    [DecidableEq CT] (pke : ExplicitCoinPKE PK SK M R CT) (H : PK → Hk)
    (A : MLKEMROAdversary PK M R Hk Z CT K) (b : Bool)
    (pk : PK) (sk : SK) (z : Z) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
    (m : M) (kRand : K) :
    let c := pke.encDet pk m (G (m, H pk)).2
    let elig : CT → Bool := fun ct =>
      decide (ct ≠ c ∧ decT pke (fun m => (G (m, H pk)).2) pk sk ct = none)
    let J' : Z × CT → K := fun x => if x.1 = z ∧ elig x.2 then Jfb x.2 else J x
    let hit := ((OracleComp.interpret (m := StateT (List Z) PMF)
      (fun q st => (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c q).map (·, mlkemLogZ q st))
      (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩)).run []).map fun x => decide (z ∈ x.2)
    OracleComp.interpret (mlkemEagerHandler pke G J' ⟨sk, pk, H pk, z⟩ c)
        (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩) true ≤
      OracleComp.interpret (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c)
        (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩) true + hit true ∧
    OracleComp.interpret (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c)
        (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩) true ≤
      OracleComp.interpret (mlkemEagerHandler pke G J' ⟨sk, pk, H pk, z⟩ c)
        (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩) true + hit true := by
  intro c elig J' hit
  set prog := A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩
  have h := mlkem_identUntilBad_log pke H pk sk z G J Jfb m
  have hfst (hd : (q : MLKEMROQuery M Hk Z CT) → PMF (MLKEMROResp R K q)) :
      OracleComp.interpret hd prog =
        ((OracleComp.interpret (m := StateT (List Z) PMF)
          (fun q st => (hd q).map (·, mlkemLogZ q st)) prog).run []).bind
          fun x => _root_.PMF.pure x.1 := by
    have hm (st : List Z) : ((OracleComp.interpret (m := StateT (List Z) PMF)
          (fun q st => (hd q).map (·, mlkemLogZ q st)) prog).run st).map Prod.fst =
        OracleComp.interpret hd prog := by
      rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.evalWith_eq_interpret]
      induction prog using OracleComp.induction generalizing st with
      | pure a => simp
      | query_bind q cont ih =>
        rw [OracleComp.runWith_freeMBind, OracleComp.runWith_query]
        simp only [OracleComp.evalWith_freeMBind, OracleComp.evalWith_query, _root_.PMF.map_bind,
          _root_.PMF.bind_map, Function.comp_def]
        exact congrArg _ (funext fun a => ih a _)
    exact (hm []).symm
  have hY : hit true =
      ((OracleComp.interpret (m := StateT (List Z) PMF)
        (fun q st => (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c q).map
          (·, mlkemLogZ q st)) prog).run []).toOuterMeasure {x | z ∈ x.2} := by
    dsimp only [hit]
    rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => by simp)
  rw [hY, hfst _, hfst _]
  exact ⟨(h.bind_apply_le prog [] _ true).trans_eq (congrArg (_ + ·) (h.bad_eq prog [])),
    h.symm.bind_apply_le prog [] _ true⟩

private theorem mlkem_advantage_eagerIndCcaGame_eagerFbGame_le {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : MLKEMROQueryBounds A qG qJ) {pSeed : ℝ≥0}
    (hp : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed) (b : Bool) :
    (Game.advantage (mlkemEagerIndCcaGame pke sampleMsg sampleSeed sampleKey H A b)
        (mlkemEagerFbGame pke sampleMsg sampleKey H A b) : ℝ) ≤ qJ * (pSeed : ℝ) := by
  classical
  let expect (F : PK → SK → Z → (M × Hk → K × R) → (Z × CT → K) → (CT → K) → M → K → PMF Bool) :
      PMF Bool :=
    (ProbComp.eval pke.keyGen).bind fun ks => (ProbComp.eval sampleSeed).bind fun z =>
      (mlkemGTable pke sampleKey).bind fun G => (mlkemJTable sampleKey).bind fun J =>
        (pi fun _ : CT => ProbComp.eval sampleKey).bind fun Jfb =>
          (ProbComp.eval sampleMsg).bind fun m => (ProbComp.eval sampleKey).bind fun kRand =>
            F ks.1 ks.2 z G J Jfb m kRand
  let runReal (pk : PK) (sk : SK) (z : Z) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
      (m : M) (kRand : K) : PMF Bool :=
    let c := pke.encDet pk m (G (m, H pk)).2
    let elig : CT → Bool := fun ct =>
      decide (ct ≠ c ∧ decT pke (fun m => (G (m, H pk)).2) pk sk ct = none)
    let J' : Z × CT → K := fun x => if x.1 = z ∧ elig x.2 then Jfb x.2 else J x
    OracleComp.interpret (mlkemEagerHandler pke G J' ⟨sk, pk, H pk, z⟩ c)
      (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩)
  let runFb (pk : PK) (sk : SK) (_ : Z) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
      (m : M) (kRand : K) : PMF Bool :=
    let c := pke.encDet pk m (G (m, H pk)).2
    OracleComp.interpret (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c)
      (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩)
  let hitSeed (pk : PK) (sk : SK) (z : Z) (G : M × Hk → K × R) (J : Z × CT → K) (Jfb : CT → K)
      (m : M) (kRand : K) : PMF Bool :=
    let c := pke.encDet pk m (G (m, H pk)).2
    ((OracleComp.interpret (m := StateT (List Z) PMF)
      (fun q st => (mlkemEagerFbHandler pke G J Jfb pk sk (H pk) c q).map (·, mlkemLogZ q st))
      (A ⟨pk, c, if b then kRand else (G (m, H pk)).1⟩)).run []).map fun x => decide (z ∈ x.2)
  have heqFb : mlkemEagerFbGame pke sampleMsg sampleKey H A b = expect runFb := by
    simp only [mlkemEagerFbGame, expect, runFb]
    congr 1 with ⟨pk, sk⟩ : 1; symm; exact _root_.PMF.bind_const (ProbComp.eval sampleSeed) _
  have heqReal :
      mlkemEagerIndCcaGame pke sampleMsg sampleSeed sampleKey H A b = expect runReal := by
    simp only [mlkemEagerIndCcaGame, expect, runReal, MLKEMTransform.keyGenWith,
      MLKEMTransform.encapsWith, mlkemGTable, mlkemJTable, ProbComp.eval_bind, ProbComp.eval_pure,
      monad_bind_eq_bind, _root_.PMF.bind_bind, _root_.PMF.pure_bind]
    congr 1 with ⟨pk, sk⟩ : 1; congr 1 with z : 1; congr 1 with G : 1
    conv_lhs => rw [_root_.PMF.bind_comm _ (ProbComp.eval sampleMsg)]
    conv_rhs => enter [2, J]; rw [_root_.PMF.bind_comm _ (ProbComp.eval sampleMsg)]
    conv_rhs => rw [_root_.PMF.bind_comm _ (ProbComp.eval sampleMsg)]
    congr 1 with m : 1
    conv_lhs =>
      rw [mlkem_pi_eq_bind_map_fbTable _
        (fun ct => decide (ct ≠ pke.encDet pk m (G (m, H pk)).2 ∧
          decT pke (fun m => (G (m, H pk)).2) pk sk ct = none)) z,
        _root_.PMF.bind_bind]
    congr 1 with J : 1; rw [_root_.PMF.bind_map]; congr 1 with Jfb : 1
  have hbad : expect hitSeed true ≤ qJ * pSeed := by
    refine bind_apply_le_on_support _ fun _ _ => ?_
    iterate 5
      (rw [_root_.PMF.bind_comm (ProbComp.eval sampleSeed)]
       refine bind_apply_le_on_support _ fun _ _ => ?_)
    dsimp only [hitSeed, _root_.PMF.map]
    rw [_root_.PMF.bind_comm (ProbComp.eval sampleSeed)]
    refine bind_apply_le_on_support _ fun x hx => ?_
    have hlen : x.2.length ≤ qJ := by
      simpa using (hq _).2.measure_le _ List.length
        (fun q st _ st' hmem => by
          have hst_eq : st' = mlkemLogZ q st := snd_eq_of_mem_support_map_pair hmem
          rw [hst_eq]; cases q <;> simp [mlkemLogZ]) hx
    have hμ : ∀ z, ((ProbComp.eval sampleSeed).map id) z ≤ pSeed := fun z => by
      rw [_root_.PMF.map_id]; exact hp z
    change ((ProbComp.eval sampleSeed).map fun z => decide (z ∈ x.2)) true ≤ _
    rw [← _root_.PMF.toOuterMeasure_apply_singleton, _root_.PMF.toOuterMeasure_map_apply]
    calc (ProbComp.eval sampleSeed).toOuterMeasure ((fun z => decide (z ∈ x.2)) ⁻¹' {true})
        ≤ (ProbComp.eval sampleSeed).toOuterMeasure {a | ∃ e ∈ x.2.map (·, ()), e.1 = id a} :=
          (ProbComp.eval sampleSeed).toOuterMeasure.mono fun a ha => by simpa using ha
      _ ≤ (x.2.map (·, ())).length * pSeed := RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hμ _
      _ ≤ qJ * pSeed := by rw [List.length_map]; gcongr
  have hexp_add (F₁ F₂ F₃ : _) (h : ∀ pk sk z G J Jfb m kRand,
      F₁ pk sk z G J Jfb m kRand true ≤
        F₂ pk sk z G J Jfb m kRand true + F₃ pk sk z G J Jfb m kRand true) :
      expect F₁ true ≤ expect F₂ true + expect F₃ true := by
    iterate 7 refine bind_apply_le_add_on_support _ _ fun _ _ => ?_
    exact h _ _ _ _ _ _ _ _
  have hB : ((qJ : ℝ≥0∞) * pSeed) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top qJ) ENNReal.coe_ne_top
  rw [heqReal, heqFb]
  refine (Game.advantage_le_of_apply_le hB
    ((hexp_add _ _ _ fun pk sk z G J Jfb m kRand =>
      (mlkem_eager_pointwise_le pke H A b pk sk z G J Jfb m kRand).1).trans (by gcongr))
    ((hexp_add _ _ _ fun pk sk z G J Jfb m kRand =>
      (mlkem_eager_pointwise_le pke H A b pk sk z G J Jfb m kRand).2).trans
        (by gcongr))).trans_eq ?_
  simp [ENNReal.toReal_mul]

/-! #### Hop 2: Exact reduction from `mlkemEagerFbGame` to `FO-notbot`'s `eagerFbGame` -/

/-- Typed oracle handler mapping `MLKEMROQuery` calls into `FO-notbot` `ROQuery` calls. -/
@[expose] def mlkemToFoHandler {PK M R Hk Z CT K : Type} [DecidableEq Hk]
    (encDet : PK → M → R → CT) (H : PK → Hk) (gAux : M × Hk → K × R) (jTbl : Z × CT → K)
    (pk : PK) : (q : MLKEMROQuery M Hk Z CT) →
    OracleComp (ROResp (M := M) (CT := CT) R K) (MLKEMROResp R K q)
  | .G (m, h) =>
    if h = H pk then do
      let r ← OracleComp.query (ROQuery.G m)
      let k ← OracleComp.query (ROQuery.H (false, m, encDet pk m r))
      return (k, r)
    else pure (gAux (m, h))
  | .J x => pure (jTbl x)
  | .decaps c => OracleComp.query (ROQuery.decaps c)

/-- Typed reduction adversary simulating `MLKEMROAdversary` against `FO-notbot`. -/
@[expose] noncomputable def mlkemToFoAdversary {PK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [DecidableEq Hk]
    (encDet : PK → M → R → CT) (sampleCoins : ProbComp R) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) :
    RandomizedROAdversary PK M R CT K where
  Coins := (Fin (Fintype.card (M × Hk)) → K × R) × (Fin (Fintype.card (Z × CT)) → K) × A.Coins
  coins := do
    let gAux ← OracleComp.replicateFin (Fintype.card (M × Hk))
      (Prod.mk <$> sampleKey <*> sampleCoins)
    let jTbl ← OracleComp.replicateFin (Fintype.card (Z × CT)) sampleKey
    let ω ← A.coins
    return (gAux, jTbl, ω)
  run := fun (gAux, jTbl, ω) ch =>
    OracleComp.interpret
      (mlkemToFoHandler encDet H (fun x => gAux (Fintype.equivFin (M × Hk) x))
        (fun x => jTbl (Fintype.equivFin (Z × CT) x)) ch.pk)
      (A.run ω ch)

private theorem mlkemToFoAdversary_queryBounds {PK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [DecidableEq Hk]
    (encDet : PK → M → R → CT) (sampleCoins : ProbComp R) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) {qG qJ : ℕ}
    (hq : A.QueryBounds qG qJ) :
    (mlkemToFoAdversary encDet sampleCoins sampleKey H A).QueryBounds qG qG := by
  intro ⟨gAux, jTbl, ω⟩ ch
  have hq_cost (cost : ROQuery M CT → ℕ)
      (hstep : ∀ m, OracleComp.IsCostBounded cost (do
        let r ← OracleComp.query (spec := ROResp (M := M) (CT := CT) R K) (ROQuery.G m)
        let k ← OracleComp.query (spec := ROResp (M := M) (CT := CT) R K)
          (ROQuery.H (false, m, encDet ch.pk m r))
        return (k, r)) 1)
      (hdec : ∀ c, cost (ROQuery.decaps c) = 0) :
      OracleComp.IsCostBounded cost (OracleComp.interpret
        (mlkemToFoHandler encDet H (fun x => gAux (Fintype.equivFin (M × Hk) x))
          (fun x => jTbl (Fintype.equivFin (Z × CT) x)) ch.pk) (A.run ω ch)) qG := by
    refine OracleComp.IsCostBounded.interpret (fun q => ?_) (hq ω ch).1
    cases q with
    | G x => rcases x with ⟨m, h⟩; dsimp only [mlkemToFoHandler]; split_ifs
        <;> [exact hstep m; exact OracleComp.IsCostBounded.pure _ _]
    | J _ => exact OracleComp.IsCostBounded.pure _ _
    | decaps c => exact (OracleComp.IsCostBounded.query (ROQuery.decaps c)).mono (by simp [hdec c])
  refine ⟨hq_cost _ (fun m => ?_) (fun _ => rfl), hq_cost _ (fun m => ?_) (fun _ => rfl)⟩ <;>
  · exact ((OracleComp.IsCostBounded.query (ROQuery.G m)).bind fun r =>
      (OracleComp.IsCostBounded.query (ROQuery.H (false, m, encDet ch.pk m r))).bind fun k =>
        OracleComp.IsCostBounded.pure (k, r) 0).mono (by simp)

private noncomputable def mlkemGlueG {PK M R Hk CT K : Type} [DecidableEq Hk]
    (encDet : PK → M → R → CT) (H : PK → Hk) (pk : PK)
    (G_fo : M → R) (H_fo : Bool × M × CT → K) (gAux : M × Hk → K × R) : M × Hk → K × R
  | (m, h) => if h = H pk then (H_fo (false, m, encDet pk m (G_fo m)), G_fo m) else gAux (m, h)

private theorem mlkemGlueG_part1 {PK SK M R Hk CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype CT] [Finite R] [Finite K] [DecidableEq Hk]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) :
    let μ := ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
    (S.coinTable.bind fun G_fo => (S.keyTable (Bool × M × CT)).map fun H_fo =>
      fun (x : {x : M × Hk // x.2 = H pk}) =>
        (H_fo (false, x.val.1, S.pke.encDet pk x.val.1 (G_fo x.val.1)), G_fo x.val.1)) =
      pi fun _ : {x : M × Hk // x.2 = H pk} => μ := by
  classical
  intro μ
  let eM : M ≃ {x : M × Hk // x.2 = H pk} :=
    { toFun := fun m => ⟨(m, H pk), rfl⟩
      invFun := fun x => x.val.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨m, h⟩, hh⟩ => by dsimp only at hh; subst hh; rfl }
  have hμ : μ = (ProbComp.eval S.pke.sampleCoins).bind fun r =>
      (ProbComp.eval S.sampleKey).map (·, r) := by
    simp only [μ, Seq.seq, ProbComp.eval_bind, ProbComp.eval_map, _root_.PMF.map,
      Function.comp_def, _root_.PMF.bind_bind, _root_.PMF.pure_bind]
    exact _root_.PMF.bind_comm _ _ _
  have hM : (S.coinTable.bind fun G_fo => (S.keyTable (Bool × M × CT)).map fun H_fo =>
        fun m : M => (H_fo (false, m, S.pke.encDet pk m (G_fo m)), G_fo m)) =
      pi fun _ : M => μ := by
    have hinj (G_fo : M → R) :
        Function.Injective (fun m : M => (false, m, S.pke.encDet pk m (G_fo m))) :=
      fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1
    have hsplit : (pi fun _ : M => μ) = S.coinTable.bind fun G_fo =>
        (pi fun _ : M => ProbComp.eval S.sampleKey).map fun K_fo m => (K_fo m, G_fo m) := by
      have hp := congrArg (_root_.PMF.map fun (gk : (M → R) × (M → K)) m => (gk.2 m, gk.1 m))
        (pi_bind_pair (fun _ : M => ProbComp.eval S.pke.sampleCoins)
          (fun _ (_ : R) => ProbComp.eval S.sampleKey))
      rw [_root_.PMF.map_bind] at hp
      simp only [_root_.PMF.map_comp, Function.comp_def] at hp
      dsimp only [Scheme.coinTable]
      rw [← hp, ← pi_map (f := fun _ (ab : R × K) => (ab.2, ab.1))]
      congr 1 with m : 1
      rw [hμ, _root_.PMF.map_bind]
      simp only [_root_.PMF.map_comp, Function.comp_def]
    rw [hsplit]
    congr 1 with G_fo : 1
    rw [← pi_map_comp_injective (fun _ : Bool × M × CT => ProbComp.eval S.sampleKey) (hinj G_fo),
      _root_.PMF.map_comp]; rfl
  have heqv := congrArg (_root_.PMF.map fun f (x : {x : M × Hk // x.2 = H pk}) => f (eM.symm x)) hM
  rw [pi_map_comp_equiv _ eM.symm] at heqv
  rw [← heqv]
  simp only [_root_.PMF.map_bind, _root_.PMF.map_comp]; rfl

private theorem mlkemGlueG_law {PK SK M R Hk CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype CT] [Finite R] [Finite K] [DecidableEq Hk]
    (S : Scheme PK SK M R CT K) (H : PK → Hk) (pk : PK) :
    (S.coinTable.bind fun G_fo => (S.keyTable (Bool × M × CT)).bind fun H_fo =>
      (pi fun _ : M × Hk => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)).map
        (mlkemGlueG S.pke.encDet H pk G_fo H_fo)) =
      pi fun _ : M × Hk => ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins) := by
  classical
  let μ := ProbComp.eval (Prod.mk <$> S.sampleKey <*> S.pke.sampleCoins)
  let P : M × Hk → Prop := fun x => x.2 = H pk
  have hrecomb :
      (pi fun _ : M × Hk => μ) =
        ((pi fun _ : {x : M × Hk // P x} => μ).bind fun f₁ =>
          (pi fun _ : {x : M × Hk // ¬P x} => μ).map fun f₂ =>
            (Equiv.piEquivPiSubtypeProd P (fun _ => K × R)).symm (f₁, f₂)) := by
    have hs := congrArg (_root_.PMF.map (Equiv.piEquivPiSubtypeProd P (fun _ => K × R)).symm)
      (pi_map_piEquivPiSubtypeProd P (fun _ : M × Hk => μ))
    rw [_root_.PMF.map_comp] at hs
    simp only [Equiv.symm_comp_self, _root_.PMF.map_id] at hs
    rw [hs, _root_.PMF.map_bind]
    congr 1 with f₁ : 1; rw [_root_.PMF.map_comp]; rfl
  have hpart2 :
      (pi fun _ : M × Hk => μ).map (fun gAux (x : {x : M × Hk // ¬P x}) => gAux x.val) =
        pi fun _ : {x : M × Hk // ¬P x} => μ :=
    pi_map_restrict (fun x => ¬P x) (fun _ => μ)
  conv_rhs => rw [hrecomb, ← mlkemGlueG_part1 S H pk, ← hpart2]
  simp only [_root_.PMF.bind_map, _root_.PMF.bind_bind]
  congr 1 with G_fo : 1; congr 1 with H_fo : 1
  simp only [_root_.PMF.map_comp, Function.comp_def]
  apply congrArg (_root_.PMF.map · (pi fun _ => μ))
  funext gAux ⟨m, h⟩
  by_cases hh : h = H pk <;> simp [mlkemGlueG, P, hh, Equiv.piEquivPiSubtypeProd]

private theorem mlkemToFoHandler_interpret_eq {PK SK M R Hk Z CT K : Type}
    [DecidableEq Hk] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (H : PK → Hk) (pk : PK) (sk : SK)
    (G_fo : M → R) (H_fo : Bool × M × CT → K) (Hfb : CT → K)
    (gAux : M × Hk → K × R) (jTbl : Z × CT → K) (mStar : M) :
    ∀ q : MLKEMROQuery M Hk Z CT,
      OracleComp.interpret (ROQuery.dispatch (PMF.pure ∘ G_fo) (PMF.pure ∘ H_fo)
          (fun c => PMF.pure (some (match decT pke G_fo pk sk c with
            | some m' => H_fo (false, m', c) | none => Hfb c)))
          (pke.encDet pk mStar (G_fo mStar)))
        (mlkemToFoHandler pke.encDet H gAux jTbl pk q) =
      mlkemEagerFbHandler pke (mlkemGlueG pke.encDet H pk G_fo H_fo gAux) jTbl Hfb pk sk
        (H pk) (pke.encDet pk mStar (G_fo mStar)) q
  | .G (m, h) => by
    dsimp only [mlkemToFoHandler]
    split_ifs with hh <;>
      simp [mlkemEagerFbHandler, MLKEMROQuery.dispatch, mlkemGlueG, hh]
  | .J x => by simp [mlkemToFoHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch]
  | .decaps c => by
    simp only [mlkemToFoHandler, mlkemEagerFbHandler, MLKEMROQuery.dispatch]
    by_cases hc : c = pke.encDet pk mStar (G_fo mStar)
    · simp [hc, ROQuery.dispatch]
    · simp only [hc, ↓reduceIte, OracleComp.interpret_query, ROQuery.dispatch]
      have hg2 : (fun m => (mlkemGlueG pke.encDet H pk G_fo H_fo gAux (m, H pk)).2) = G_fo := by
        funext m; simp [mlkemGlueG]
      rw [hg2]
      cases hdec : decT pke G_fo pk sk c with
      | none => simp
      | some m' =>
        have henc : pke.encDet pk m' (G_fo m') = c := encT_of_decT_eq_some hdec
        simp [mlkemGlueG, henc]

private theorem mlkem_eagerFbGame_eq_fo_eagerFbGame {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq Hk] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleKey : ProbComp K)
    (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K) (b : Bool) :
    let S : Scheme PK SK M R CT K := ⟨pke, sampleMsg, sampleKey⟩
    let B := mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A
    (ProbComp.eval A.coins).bind (fun ω => mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b) =
      (ProbComp.eval B.coins).bind (fun ω' => S.eagerFbGame (B.run ω') b) := by
  intro S B
  have hg : (ProbComp.eval (OracleComp.replicateFin (Fintype.card (M × Hk))
        (Prod.mk <$> sampleKey <*> pke.sampleCoins))).map
      (fun f x => f (Fintype.equivFin (M × Hk) x)) = mlkemGTable pke sampleKey := by
    rw [ProbComp.eval_replicateFin]; exact pi_map_comp_equiv _ (Fintype.equivFin (M × Hk))
  have hj : (ProbComp.eval (OracleComp.replicateFin (Fintype.card (Z × CT)) sampleKey)).map
      (fun f x => f (Fintype.equivFin (Z × CT) x)) = mlkemJTable sampleKey := by
    rw [ProbComp.eval_replicateFin]; exact pi_map_comp_equiv _ (Fintype.equivFin (Z × CT))
  dsimp only [B, mlkemToFoAdversary]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, _root_.PMF.bind_bind, _root_.PMF.pure_bind]
  pmf_hoist (ProbComp.eval A.coins); congr 1 with ω : 1
  simp only [mlkemEagerFbGame, Scheme.eagerFbGame, Scheme.keyGenNotBot, Scheme.encapsNotBot,
    Scheme.encapsBot, encT, ProbComp.eval_bind, ProbComp.eval_pure, monad_bind_eq_bind,
    _root_.PMF.bind_bind, _root_.PMF.pure_bind]
  have hkill_s (pk : PK) (sk : SK) (G_fo : M → R) (H_fo : Bool × M × CT → K)
      (Hfb : CT → K) (cStar : CT) (s : M) :
      S.eagerFbHandler G_fo H_fo Hfb ⟨sk, pk, s⟩ cStar =
        fun q => ROQuery.dispatch (PMF.pure ∘ G_fo) (PMF.pure ∘ H_fo)
          (fun c => PMF.pure (some (match decT pke G_fo pk sk c with
            | some m' => H_fo (false, m', c) | none => Hfb c))) cStar q := rfl
  simp only [hkill_s]
  pmf_hoist (ProbComp.eval pke.keyGen); congr 1 with ⟨pk, sk⟩ : 1; dsimp only
  conv_rhs => enter [2, gAux, 2, jTbl]; rw [_root_.PMF.bind_const]
  have hreidx_g : ∀ f : (M × Hk → K × R) → PMF Bool,
      (ProbComp.eval (OracleComp.replicateFin (Fintype.card (M × Hk))
        (Prod.mk <$> sampleKey <*> pke.sampleCoins))).bind
        (fun gAux => f (fun x => gAux (Fintype.equivFin (M × Hk) x))) =
      (mlkemGTable pke sampleKey).bind f := fun f => by rw [← hg, _root_.PMF.bind_map]; rfl
  have hreidx_j : ∀ f : (Z × CT → K) → PMF Bool,
      (ProbComp.eval (OracleComp.replicateFin (Fintype.card (Z × CT)) sampleKey)).bind
        (fun jTbl => f (fun x => jTbl (Fintype.equivFin (Z × CT) x))) =
      (mlkemJTable sampleKey).bind f := fun f => by rw [← hj, _root_.PMF.bind_map]; rfl
  dsimp only [mlkemGTable, mlkemJTable, S] at *
  rw [← mlkemGlueG_law ⟨pke, sampleMsg, sampleKey⟩ H pk]
  simp only [Scheme.coinTable, Scheme.keyTable, _root_.PMF.bind_map, _root_.PMF.bind_bind,
    Function.comp_def]
  conv_lhs => enter [2, G_fo, 2, H_fo]; rw [← hreidx_g]
  conv_lhs => enter [2, G_fo, 2, H_fo, 2, gAux]; rw [← hreidx_j]
  pmf_hoist (ProbComp.eval (OracleComp.replicateFin (Fintype.card (M × Hk))
    (Prod.mk <$> sampleKey <*> pke.sampleCoins)))
  congr 1 with gAux : 1
  pmf_hoist (ProbComp.eval (OracleComp.replicateFin (Fintype.card (Z × CT)) sampleKey))
  congr 1 with jTbl : 1; congr 1 with G_fo : 1; congr 1 with H_fo : 1; congr 1 with Jfb : 1
  congr 1 with mStar : 1; congr 1 with kRand : 1
  simp only [mlkemGlueG, ↓reduceIte]; rw [OracleComp.interpret_interpret]
  exact congrArg (OracleComp.interpret · _) (funext fun q =>
    (mlkemToFoHandler_interpret_eq pke H pk sk G_fo H_fo Jfb _ _ mStar q).symm)

private theorem mlkemRoIndCcaGame_closeTo_eagerFbGame {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Fintype CT] [Finite R] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ) {pSeed : ℝ≥0}
    (hseed : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed) (b : Bool) :
    CloseTo
      (ProbComp.eval (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) b))
      ((ProbComp.eval A.coins).bind fun ω => mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b)
      (qJ * pSeed) := by
  simp only [MLKEMRandomizedROAdversary.play, ProbComp.eval_bind]
  have hsum : (∑' ω, ProbComp.eval A.coins ω * ((qJ : ℝ≥0∞) * pSeed)) = qJ * pSeed := by
    rw [ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul]
  rw [← hsum]
  refine CloseTo.bind_right_tsum _ fun ω _ => Game.closeTo_iff_coe_advantage_le.mpr ?_
  rw [eval_mlkemRoIndCcaGame_eq_eager]
  refine (ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal
    (mlkem_advantage_eagerIndCcaGame_eagerFbGame_le pke sampleMsg sampleSeed sampleKey H
      (A.run ω) (hq ω) hseed b))).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]

/-- **Concrete ROM IND-CCA2 security for `MLKEMTransform`**: bounds `mlkemIndCcaRomAdvantage`
faithfully by twice the two-stage IND-CPA advantage of `S.romCpaReduction B`, the `J(z, c)` seed
guessing term `2 * qJ * pSeed`, the `G` guessing term `4 * qG / |M|`, and the `δ`-correctness
error `2 * (2 * qG + 1) * δ`. -/
theorem mlkemTransform_indCcaRomAdvantage_le {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Nonempty M] [Fintype Hk] [Fintype Z] [Finite R] [Fintype CT] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ)
    (hmsg : ProbComp.eval sampleMsg = PMF.uniformOfFintype M)
    {pSeed : ℝ≥0} (hseed : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed)
    {δ : ℝ} (hδ : pke.DeltaCorrect δ) :
    (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤
      2 * (pke.cpaAdvantage ((⟨pke, sampleMsg, sampleKey⟩ : Scheme PK SK M R CT K).romCpaReduction
        (mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A)) : ℝ) +
        2 * (qJ : ℝ) * (pSeed : ℝ) + 4 * (qG : ℝ) / Fintype.card M +
        2 * ((2 * qG + 1 : ℕ) : ℝ) * δ := by
  let S : Scheme PK SK M R CT K := ⟨pke, sampleMsg, sampleKey⟩
  let B := mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A
  have hB : B.QueryBounds qG qG :=
    mlkemToFoAdversary_queryBounds pke.encDet pke.sampleCoins sampleKey H A hq
  have hAdv1 : (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤
      (Game.advantage
        ((ProbComp.eval A.coins).bind fun ω =>
          mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) false)
        ((ProbComp.eval A.coins).bind fun ω =>
          mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) true) : ℝ) +
        2 * (qJ : ℝ) * (pSeed : ℝ) := by
    have hbd (b : Bool) : (Game.advantage
        (ProbComp.eval (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) b))
        ((ProbComp.eval A.coins).bind fun ω =>
          mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b) : ℝ) ≤
        qJ * pSeed := by
      have hc := Game.closeTo_iff_coe_advantage_le.mp
        (mlkemRoIndCcaGame_closeTo_eagerFbGame pke sampleMsg sampleSeed sampleKey H A hq hseed b)
      ennreal_to_real using hc
    have htri := Game.advantage_four_le
      (fun b => ProbComp.eval (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) b))
      (fun b => (ProbComp.eval A.coins).bind fun ω =>
        mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b)
      (hbd false) (le_refl _) (hbd true)
    change (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤ _ at htri
    linarith
  have hCpl (b : Bool) : (ProbComp.eval B.coins).bind (fun ω' => S.eagerFbGame (B.run ω') b) =
      ProbComp.eval (B.play S.coupledGame b) := by
    simp only [RandomizedROAdversary.play, ProbComp.eval_bind]
    congr 1 with ω' : 1
    rw [← S.eagerCoupledGame_eq_eagerFbGame, ← S.eval_coupledGame_eq_eagerCoupledGame]
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg.trans hδ
  have hmix := B.advantage_play_le S.coupledGame (S.simFilterOwExperiment fun _ _ _ => true)
    (by positivity : 0 ≤ 2 * ((qG + qG + 1 : ℕ) : ℝ) * δ) fun ω' =>
      (S.advantage_coupledGame_le (B.run ω') (hB ω') hδ).trans_eq (by ring)
  have how := S.succProbability_simFilterOwExperiment_le (fun _ _ _ => true) B hB hmsg
  rw [mlkem_eagerFbGame_eq_fo_eagerFbGame, mlkem_eagerFbGame_eq_fo_eagerFbGame,
    hCpl false, hCpl true] at hAdv1
  change _ ≤ (Experiment.advantage (B.play S.coupledGame false) (B.play S.coupledGame true) : ℝ) +
    2 * (qJ : ℝ) * (pSeed : ℝ) at hAdv1
  have hcard : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have heq : 2 * (((qG : ℝ) + qG) / Fintype.card M) = 4 * qG / Fintype.card M := by ring
  have heq2 : ((qG + qG + 1 : ℕ) : ℝ) = ((2 * qG + 1 : ℕ) : ℝ) := by push_cast; ring
  change (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤ _
  dsimp only [S, B, Scheme.romCpaReduction] at how hmix hAdv1 ⊢
  rw [heq2] at hmix; linarith [heq]

/-- **One-hop ROM IND-CCA2 reduction from `MLKEMTransform` to `FO-notbot`**: bounds
`mlkemIndCcaRomAdvantage` directly by the `FO-notbot` ROM IND-CCA2 advantage of
`mlkemToFoAdversary` plus the seed-guessing term `2 * qJ * pSeed` and message-guessing term
`2 * qG * pMsg` (`Scheme.advantage_eagerIndCcaGame_eagerFbGame_le`). -/
theorem mlkemTransform_indCcaRomAdvantage_le_fo {PK SK M R Hk Z CT K : Type}
    [Fintype M] [Fintype Hk] [Fintype Z] [Finite R] [Fintype CT] [Finite K]
    [DecidableEq M] [DecidableEq Hk] [DecidableEq Z] [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleMsg : ProbComp M) (sampleSeed : ProbComp Z)
    (sampleKey : ProbComp K) (H : PK → Hk) (A : MLKEMRandomizedROAdversary PK M R Hk Z CT K)
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ) {pMsg : ℝ≥0}
    (hmsg : ∀ m, ProbComp.eval sampleMsg m ≤ pMsg) {pSeed : ℝ≥0}
    (hseed : ∀ z, ProbComp.eval sampleSeed z ≤ pSeed) :
    (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤
      (Experiment.advantage
        ((mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A).play
          (⟨pke, sampleMsg, sampleKey⟩ : Scheme PK SK M R CT K).roIndCcaGame false)
        ((mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A).play
          (⟨pke, sampleMsg, sampleKey⟩ : Scheme PK SK M R CT K).roIndCcaGame true) : ℝ) +
        2 * (qJ : ℝ) * (pSeed : ℝ) + 2 * (qG : ℝ) * (pMsg : ℝ) := by
  let S : Scheme PK SK M R CT K := ⟨pke, sampleMsg, sampleKey⟩
  let B := mlkemToFoAdversary pke.encDet pke.sampleCoins sampleKey H A
  have hB : B.QueryBounds qG qG :=
    mlkemToFoAdversary_queryBounds pke.encDet pke.sampleCoins sampleKey H A hq
  have hFo (b : Bool) : CloseTo
      (ProbComp.eval (B.play S.roIndCcaGame b))
      ((ProbComp.eval B.coins).bind fun ω' => S.eagerFbGame (B.run ω') b) (qG * pMsg) := by
    simp only [RandomizedROAdversary.play, ProbComp.eval_bind]
    have hsum : (∑' ω', ProbComp.eval B.coins ω' * ((qG : ℝ≥0∞) * pMsg)) = qG * pMsg := by
      rw [ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul]
    rw [← hsum]
    refine CloseTo.bind_right_tsum _ fun ω' _ => Game.closeTo_iff_coe_advantage_le.mpr ?_
    rw [S.eval_roIndCcaGame_eq_eagerIndCcaGame]
    refine (ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal
      (S.advantage_eagerIndCcaGame_eagerFbGame_le (B.run ω') (hB ω') hmsg b))).trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  have hbd1 (b : Bool) : (Game.advantage
      (ProbComp.eval (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) b))
      ((ProbComp.eval A.coins).bind fun ω =>
        mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b) : ℝ) ≤ qJ * pSeed := by
    have hc := Game.closeTo_iff_coe_advantage_le.mp
      (mlkemRoIndCcaGame_closeTo_eagerFbGame pke sampleMsg sampleSeed sampleKey H A hq hseed b)
    ennreal_to_real using hc
  have hbd2 (b : Bool) : (Game.advantage
      ((ProbComp.eval B.coins).bind fun ω' => S.eagerFbGame (B.run ω') b)
      (ProbComp.eval (B.play S.roIndCcaGame b)) : ℝ) ≤ qG * pMsg := by
    have hc := Game.closeTo_iff_coe_advantage_le.mp (hFo b).symm; ennreal_to_real using hc
  have htri1 := Game.advantage_four_le
    (fun b => ProbComp.eval (A.play (mlkemRoIndCcaGame pke sampleMsg sampleSeed sampleKey H) b))
    (fun b => (ProbComp.eval A.coins).bind fun ω =>
      mlkemEagerFbGame pke sampleMsg sampleKey H (A.run ω) b)
    (hbd1 false) (le_refl _) (hbd1 true)
  have htri2 := Game.advantage_four_le
    (fun b => (ProbComp.eval B.coins).bind fun ω' => S.eagerFbGame (B.run ω') b)
    (fun b => ProbComp.eval (B.play S.roIndCcaGame b))
    (hbd2 false) (le_refl _) (hbd2 true)
  rw [mlkem_eagerFbGame_eq_fo_eagerFbGame, mlkem_eagerFbGame_eq_fo_eagerFbGame] at htri1
  change (mlkemIndCcaRomAdvantage pke sampleMsg sampleSeed sampleKey H A : ℝ) ≤ _ at htri1
  have hadv : (Game.advantage
      (ProbComp.eval (B.play S.roIndCcaGame false))
      (ProbComp.eval (B.play S.roIndCcaGame true)) : ℝ) =
      (Experiment.advantage (B.play S.roIndCcaGame false)
        (B.play S.roIndCcaGame true) : ℝ) := rfl
  linarith [htri1, htri2, hadv]

/-- **Concrete ROM IND-CCA2 bound for FIPS 203 ML-KEM** (`[NISTFIPS203]`,
`[HofheinzHoevelmannsKiltz2017]`): combines `mlkemTransform_indCcaRomAdvantage_le`,
K-PKE Module-LWE IND-CPA (`cpaAdvantage_le`), and K-PKE Hoeffding failure
(`mlkem_kpke_deltaCorrect_le`). -/
theorem mlkem_concrete_indcca2_le (P : Params) [NeZero P.q]
    (H : PublicKey P → Fin 256 → Bool)
    (A : MLKEMRandomizedROAdversary (PublicKey P) (Fin P.n → Bool) (Coins P)
      (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext P) (Fin 256 → Bool))
    {qG qJ : ℕ} (hq : A.QueryBounds qG qJ)
    {B : ℕ} {B₁ B₂ : ℝ} (hB : 4 * B + 2 < P.q)
    (hsum : B₁ + B₂ + P.η₂ + roundDiv P.q (2 ^ (P.dv + 1)) ≤ B)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) :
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
        2 * (qJ : ℝ) / 2 ^ 256 + 4 * (qG : ℝ) / 2 ^ P.n +
        2 * ((2 * qG + 1 : ℕ) : ℝ) * mlkemDeltaBound P B₁ B₂ := by
  intro pke S cred
  have hcpa := NNReal.coe_le_coe.mpr (cpaAdvantage_le P cred)
  have hseed : ∀ z : Fin 256 → Bool,
      ProbComp.eval (ProbComp.uniform (Fin 256 → Bool)) z ≤ ((2 : ℝ≥0) ^ 256)⁻¹ := by
    intro z; rw [ProbComp.eval_uniform, PMF.uniformOfFintype_apply]; norm_num
  have hm := mlkemTransform_indCcaRomAdvantage_le pke (ProbComp.uniform (Fin P.n → Bool))
    (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H A hq
    (ProbComp.eval_uniform _) hseed (mlkem_kpke_deltaCorrect_le P hB hsum hB₁ hB₂)
  have hcard : (Fintype.card (Fin P.n → Bool) : ℝ) = 2 ^ P.n := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hdiv : 2 * (qJ : ℝ) * ((((2 : ℝ≥0) ^ 256)⁻¹ : ℝ≥0) : ℝ) = 2 * (qJ : ℝ) / 2 ^ 256 := by
    simp [div_eq_mul_inv]
  rw [hcard, hdiv] at hm
  cast_linarith [hcpa, hm]

end Cslib.Crypto.MLKEM
