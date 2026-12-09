/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BGLS
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.IID.Marked
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap

/-!
# BGLS distinct-message aggregate security: fixed-group typed ROM step

This module complements `CslibFrontier.Crypto.Computational.Pairing.BGLS` by formalizing the
**fixed-group typed random-oracle model (ROM) intermediate step** for distinct-message BGLS
aggregate unforgeability without knowledge-of-secret-key (KOSK) registration (after
[BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): given a `ZMod q`-linear pairing
homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` satisfying `ψ g₁ = g₀` (generalizing symmetric Type-1 pairings
`G₁ = G₀` with `ψ = LinearMap.id`), any call-bounded aggregate forger making at most `Qs` signing
queries and `Qro` random-oracle hash queries and outputting at most `N ≥ 1` keys on pairwise
distinct messages (`ms.Nodup`) has forging probability `Game.succProbability (distinctGame P d N A)`
at most `2.72 * (Qs + N)` times the co-CDH success probability of the explicit banked Coron
co-CDH reduction `bankedReduction`.

This module does **not** prove an asymptotic word-level aggregate EUF-CMA theorem:
`bankedReduction` is an uncertified fixed-group typed ROM reduction without a word-level `IsPPT`
certificate. Word-level efficiency certification and asymptotic security remain open in #5293 and
#5739.

## Main definitions

* `Cslib.Crypto.BGLS.distinctGame`: fixed-group typed ROM distinct-message BGLS aggregate EUF-CMA
  game (`ms.Nodup`, no KOSK).
* `Cslib.Crypto.BGLS.bankedLookupList`, `Cslib.Crypto.BGLS.bankedReductionFinish`,
  `Cslib.Crypto.BGLS.bankedReduction`: exposed presampled Coron co-CDH reduction for
  distinct-message BGLS aggregate forgers.

## Main results

* `Cslib.Crypto.BGLS.distinctGame_eq`: specification equation for `distinctGame`.
* `Cslib.Crypto.BGLS.succProbability_distinctGame_le_of_banked`,
  `Cslib.Crypto.BGLS.succProbability_distinctGame_le_coCdh`: intermediate fixed-group typed ROM
  Coron co-CDH bounds for distinct-message BGLS (no KOSK, assuming `ψ : G₁ →ₗ[ZMod q] G₀` with
  `ψ g₁ = g₀`).

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.2 (pp. 631–633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.PairingGroupFamily
open scoped ENNReal NNReal

section DistinctMessage

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

private abbrev FSpec :=
  ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)

private abbrev BankTable (Val : Type) := List (List Bool × (Val × ℕ))

/-- Fixed-group typed ROM distinct-message BGLS aggregate EUF-CMA game (intermediate model step
after [BonehGentryLynnShacham2003], without KOSK): accepts iff `pks.length ≤ N`, the forged
messages `ms` are pairwise distinct (`ms.Nodup`), `AggregateSignature.asigFresh` holds, and
`verify` passes under the shared lazy random oracle. -/
noncomputable def distinctGame [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : Forger P d) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let pk := α • P.G₁.generator d
  let c ← A.coins
  let ⟨forged, cache, signed⟩ ←
    (interpret (handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
  let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
  return (decide (forged.pks.length ≤ N) && decide forged.ms.Nodup &&
    AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig))

/-- Specification equation for `distinctGame`. -/
theorem distinctGame_eq [Fintype (P.G₀.Carrier d)] (N : ℕ) (A : Forger P d) :
    distinctGame P d N A = do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let pk := α • P.G₁.generator d
      let c ← A.coins
      let ⟨forged, cache, signed⟩ ←
        (interpret (handler (P.blsTypedROMScheme d) α) (A.forge pk c)).run ([], [])
      let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache
      return (decide (forged.pks.length ≤ N) && decide forged.ms.Nodup &&
        AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
        decide (verify (P.pair d) (P.G₁.generator d) forged.pks hs.1 forged.sig)) := by
  rfl

/-- Sequentially look up (or allocate from `samples`) the banked Coron sample `(c, ρ)` for each
message in `ms`, advancing the step counter by `1` per entry. -/
@[expose] def bankedLookupList (samples : List (Bool × ZMod (P.G₀.order d))) :
    List (List Bool) →
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × ℕ →
    List (Bool × ZMod (P.G₀.order d))
  | [], _ => []
  | m :: ms, (table, count) =>
    match table.lookup m with
    | some (val, _) => val :: bankedLookupList samples ms (table, count + 1)
    | none =>
      let val := samples.getD count (false, 0)
      val :: bankedLookupList samples ms ((m, (val, count)) :: table, count + 1)

/-- Finish the banked Coron co-CDH reduction for a distinct-message BGLS aggregate forger:
if un-aborted and `out.pks.length = out.ms.length ≤ N`, look up the Coron samples `(cᵢ, ρᵢ)` of
`out.ms` and return `out.sig - ∑ᵢ (if cᵢ then ρᵢ • u₀ else ρᵢ • ψ pkᵢ)`. -/
@[expose] def bankedReductionFinish
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (u₀ : P.G₀.Carrier d) (samples : List (Bool × ZMod (P.G₀.order d)))
    (out : Forgery P d) :
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ → P.G₀.Carrier d
  | (table, aborted, count) =>
    if aborted then 0
    else if out.pks.length = out.ms.length ∧ out.ms.length ≤ N then
      let entries := bankedLookupList P d samples out.ms (table, count)
      out.sig - (List.zipWith
        (fun e pk => if e.1 then e.2 • u₀ else e.2 • ψ pk) entries out.pks).sum
    else 0

/-- Uncertified fixed-group typed ROM banked Coron co-CDH reduction for distinct-message BGLS
(exposed to match `PairingGroupFamily.blsBankedReduction`): samples `K` i.i.d. coins `cs ~ coin`
and scalars `rhos ~ Unif(ZMod q)`, runs `A` under `PairingGroupFamily.blsBankedReductionStep`,
and extracts `(α * β) • g₀` via `bankedReductionFinish`. Word-level `IsPPT` certification is
tracked in #5293 and #5739. -/
@[expose] noncomputable def bankedReduction
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d) (N : ℕ)
    (A : Forger P d) (K : ℕ) (coin : PMF Bool)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) :
    PMF (P.G₀.Carrier d) :=
  A.coins.bind fun s =>
    (PMF.iid coin K).bind fun cs =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) K).map fun rhos =>
        let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
        let ⟨out, st⟩ := (OracleComp.interpret (P.blsBankedReductionStep d u₀ v₀ samples)
          (A.forge u₁ s)).run ([], false, 0)
        bankedReductionFinish P d ψ N u₀ samples out st

/-! #### Algebraic extraction using `ψ : G₁ →ₗ[ZMod q] G₀` -/

private theorem pair_psi_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (pk : P.G₁.Carrier d) :
    P.pair d (ψ pk) (P.G₁.generator d) = P.pair d (P.G₀.generator d) pk := by
  obtain ⟨x, hx⟩ := P.G₁.toFamily.smul_generator_surjective d pk
  let x' : ZMod (P.G₀.order d) := x
  have hx' : x' • P.G₁.generator d = pk := hx
  rw [← hx', map_smul, hψ, map_smul, LinearMap.smul_apply, map_smul]

private theorem pair_coronSampleElem_false
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d))
    {e : Bool × ZMod (P.G₀.order d)} (he : e.1 = false) (pk : P.G₁.Carrier d) :
    P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk =
      P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) (P.G₁.generator d) := by
  simp only [coronSampleElem, he, Bool.false_eq_true, ↓reduceIte,
    map_smul, LinearMap.smul_apply, pair_psi_eq P d ψ hψ pk]

private theorem pair_sub_banked_eq (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) (α β : ZMod (P.G₀.order d)) :
    ∀ (es : List (Bool × ZMod (P.G₀.order d))) (pks : List (P.G₁.Carrier d)) (idx : Option ℕ)
      (hlen : es.length = pks.length),
      (∀ j, idx = some j → ∃ hj : j < pks.length,
        pks[j] = α • P.G₁.generator d ∧ (es[j]'(by omega)).1 = true) →
      (∀ (i : ℕ) (hi : i < es.length), idx ≠ some i → es[i].1 = false) →
      (List.zipWith (fun e pk => P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) pk)
        es pks).sum - P.pair d (List.zipWith (fun e pk =>
          if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ pk) es pks).sum
          (P.G₁.generator d) =
        if idx.isSome then P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d) else 0
  | [], [], none, _, _, _ => by simp
  | [], _, some j, hlen, hidx, _ => by
    obtain ⟨hj, _⟩ := hidx j rfl
    simp only [List.length_nil] at hlen
    omega
  | _ :: _, [], _, hlen, _, _ => by cases hlen
  | e :: es, pk :: pks, some 0, hlen, hidx, hf => by
    obtain ⟨_, hpk, ht⟩ := hidx 0 rfl
    simp only [List.getElem_cons_zero] at hpk ht
    subst hpk
    have hh : P.pair d (P.coronSampleElem d (β • P.G₀.generator d) e) (α • P.G₁.generator d) -
        P.pair d (if e.1 then e.2 • (α • P.G₀.generator d) else e.2 • ψ (α • P.G₁.generator d))
          (P.G₁.generator d) = P.pair d ((α * β) • P.G₀.generator d) (P.G₁.generator d) := by
      simp only [coronSampleElem, ht, ↓reduceIte, map_add, LinearMap.add_apply,
        map_smul, LinearMap.smul_apply, smul_add, smul_smul, mul_comm e.2 α, add_sub_cancel_right]
    have ih := pair_sub_banked_eq ψ hψ α β es pks none (by simpa using hlen)
      (fun _ h => by cases h) (fun i hi _ => hf (i + 1) (Nat.succ_lt_succ hi) (by simp))
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ih
    simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply,
      Option.isSome_some, ↓reduceIte]
    rw [add_sub_add_comm, hh, ih, add_zero]
  | e :: es, pk :: pks, none, hlen, _, hf => by
    have hh := pair_coronSampleElem_false P d ψ hψ α β (e := e) (hf 0 (Nat.succ_pos _) (by simp)) pk
    have ih := pair_sub_banked_eq ψ hψ α β es pks none (by simpa using hlen)
      (fun _ h => by cases h) (fun i hi _ => hf (i + 1) (Nat.succ_lt_succ hi) (by simp))
    simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply] at ih ⊢
    rw [hh, add_sub_add_left_eq_sub, ih]
  | e :: es, pk :: pks, some (j + 1), hlen, hidx, hf => by
    have hh := pair_coronSampleElem_false P d ψ hψ α β (e := e) (hf 0 (Nat.succ_pos _) (by simp)) pk
    have ih := pair_sub_banked_eq ψ hψ α β es pks (some j) (by simpa using hlen)
      (fun k hk => by
        cases hk
        obtain ⟨hj, hpk, ht⟩ := hidx (j + 1) rfl
        exact ⟨by simpa using hj, by simpa using hpk, by simpa using ht⟩)
      (fun i hi hne => hf (i + 1) (Nat.succ_lt_succ hi) fun h => hne (by simpa using h))
    simp only [List.zipWith_cons_cons, List.sum_cons, map_add, LinearMap.add_apply,
      Option.isSome_some] at ih ⊢
    rw [hh, add_sub_add_left_eq_sub, ih]

/-! #### Banked presampling bridge reusing `PairingGroupFamily` banked helpers -/

private structure CoreOut where
  forged : Forgery P d
  signed : List (List Bool)
  hashes : List (P.G₀.Carrier d)

private def runCore (N : ℕ) (α : ZMod (P.G₀.order d))
    (prog : OracleComp (FSpec P d) (Forgery P d)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (CoreOut P d) := do
  let ⟨forged, signed⟩ ← (OracleComp.interpret (P.blsCoreHandler d α) prog).run []
  if forged.ms.length ≤ N then
    let hs ← hashAll P d forged.ms
    return ⟨forged, signed, hs⟩
  else
    return ⟨forged, signed, []⟩

private def wonPred (N : ℕ) (α : ZMod (P.G₀.order d)) (x : CoreOut P d) : Bool :=
  decide (x.forged.pks.length ≤ N) && decide x.forged.ms.Nodup &&
    AggregateSignature.asigFresh (α • P.G₁.generator d) x.forged.pks x.forged.ms x.signed &&
    decide (verify (P.pair d) (P.G₁.generator d) x.forged.pks x.hashes x.forged.sig)

private theorem isQueryBounded_runCore (N : ℕ) (α : ZMod (P.G₀.order d))
    {prog : OracleComp (FSpec P d) (Forgery P d)} {Qs Qro : ℕ}
    (hs : prog.IsCostBounded signingCost Qs) (hh : prog.IsCostBounded hashCost Qro) :
    (runCore P d N α prog).IsQueryBounded (Qs + Qro + N) := by
  have htot : prog.IsQueryBounded (Qs + Qro) :=
    (hs.add hh).of_le fun q => by cases q <;> simp [signingCost, hashCost]
  have hrun : ((OracleComp.interpret (P.blsCoreHandler d α) prog).run []).IsQueryBounded
      (Qs + Qro) := IsCostBounded.run_interpret (cost' := fun _ => 1)
    (fun q _ => by cases q <;> exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _))
    htot []
  refine hrun.bind fun ⟨forged, signed⟩ => ?_
  dsimp only
  split_ifs with hlen
  · have hhash := IsCostBounded.mapM (cost := fun _ => 1) (n := 1) (inputs := forged.ms)
      fun m _ => IsCostBounded.query (spec := fun _ : List Bool => P.G₀.Carrier d) m
    exact (hhash.mono (by simp [hlen])).bind fun _ => IsCostBounded.pure _ 0
  · exact IsCostBounded.pure _ N

private theorem run_interpret_runCore [Fintype (P.G₀.Carrier d)] (N : ℕ)
    (α : ZMod (P.G₀.order d)) (prog : OracleComp (FSpec P d) (Forgery P d))
    (cache : List (List Bool × P.G₀.Carrier d)) :
    ((interpret (oracle (P.G₀.Carrier d)) (runCore P d N α prog)).run cache).map
        (wonPred P d N α ∘ Prod.fst) =
      (do
        let ⟨forged, cache', signed⟩ ←
          (interpret (handler (P.blsTypedROMScheme d) α) prog).run (cache, [])
        let hs ← (interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache'
        return wonPred P d N α ⟨forged, signed, hs.1⟩) := by
  have hinner : ((interpret (oracle (P.G₀.Carrier d))
        ((interpret (P.blsCoreHandler d α) prog).run [])).run cache) =
      ((interpret (handler (P.blsTypedROMScheme d) α) prog).run (cache, [])).map
        fun ⟨res, c', s'⟩ => ((res, s'), c') := by
    rw [run_interpret_run_interpret]
    have hmap := run_interpret_map_state
      (fun q st => ((interpret (oracle (P.G₀.Carrier d)) ((P.blsCoreHandler d α q).run st.1)).run
        st.2).map fun ((a, s'), c') => (a, (s', c')))
      (handler (P.blsTypedROMScheme d) α) Prod.swap
      (fun q ⟨s, c⟩ => by
        rcases q with m | x <;>
          (simp only [blsCoreHandler, StateT.run, interp_norm, handler, blsTypedROMScheme]
           simp [Functor.map, StateT.map, pmf_norm])) prog ([], cache)
    have hinv := congrArg (PMF.map fun (a, (c', s')) => ((a, s'), c')) hmap
    simpa [StateT.run, PMF.map_comp, Function.comp_def] using hinv
  simp only [runCore, StateT.run_bind, interpret_bind, pmf_norm, hinner]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨forged, c', s'⟩ _ => ?_
  dsimp only [Function.comp_apply]
  split_ifs with hlen
  · simp only [interp_norm, pmf_norm]
  · have hf : ∀ hs, wonPred P d N α ⟨forged, s', hs⟩ = false := fun hs =>
      Bool.eq_false_iff.mpr fun h => by
        simp only [wonPred, Bool.and_eq_true, decide_eq_true_eq] at h
        have hfr := (AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp h.1.2
        omega
    simp only [interp_norm, pmf_norm, hf, PMF.bind_const]

private def bankLookupList {Val : Type} (fallback : Val) (vals : List Val) :
    List (List Bool) → BankTable Val × ℕ → List Val
  | [], _ => []
  | m :: ms, (table, count) =>
    match table.lookup m with
    | some (val, _) => val :: bankLookupList fallback vals ms (table, count + 1)
    | none =>
      let val := vals.getD count fallback
      val :: bankLookupList fallback vals ms ((m, (val, count)) :: table, count + 1)

private theorem bankLookupList_eq_banked (samples : List (Bool × ZMod (P.G₀.order d)))
    (ms : List (List Bool)) (st : BankTable (Bool × ZMod (P.G₀.order d)) × ℕ) :
    bankLookupList (false, 0) samples ms st = bankedLookupList P d samples ms st := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih =>
    rcases st with ⟨tb, ct⟩
    simp only [bankLookupList, bankedLookupList]
    cases tb.lookup m <;> exact congrArg _ (ih _)

private theorem bankStep_hashAll_spec {Val : Type} (proj : Val → P.G₀.Carrier d) (fallback : Val)
    (vals : List Val) (ms : List (List Bool)) (st : BankTable Val × ℕ)
    (hinv : BankInv fallback vals st.1 st.2) :
    let es := bankLookupList fallback vals ms st
    let r := (OracleComp.interpret (bankStepHandler proj fallback vals) (hashAll P d ms)).run st
    es.length = ms.length ∧ r.1 = es.map proj ∧ r.2.2 = st.2 + ms.length ∧
      BankInv fallback vals r.2.1 r.2.2 ∧
      (∀ q e, st.1.lookup q = some e → r.2.1.lookup q = some e) ∧
      (∀ (j : ℕ) (hj : j < ms.length) (hj' : j < es.length),
        ∃ slot, r.2.1.lookup ms[j] = some (es[j], slot) ∧ slot < r.2.2) := by
  induction ms generalizing st with
  | nil => exact ⟨rfl, rfl, rfl, hinv, fun _ _ h => h, fun _ hj => by simp at hj⟩
  | cons m ms ih =>
    rcases st with ⟨table, count⟩
    have hcons : (OracleComp.interpret (bankStepHandler proj fallback vals)
        (hashAll P d (m :: ms))).run (table, count) =
        let s := bankStepIndexed proj fallback vals m (table, count)
        let t := (OracleComp.interpret (bankStepHandler proj fallback vals)
          (hashAll P d ms)).run s.2
        (s.1 :: t.1, t.2) := by
      simp only [hashAll, List.mapM_cons, interp_norm]
      rfl
    dsimp only
    rw [hcons]
    dsimp only [bankLookupList, bankStepIndexed, bankStep]
    have hmono1 := bankStepIndexed_lookup_mono proj fallback vals m (table, count)
    have hst1 := bankStepIndexed_step_inv proj fallback vals m hinv
    cases hlook : table.lookup m with
    | some e =>
      simp only [bankStepIndexed, bankStep, hlook] at hst1
      obtain ⟨hinv1, ⟨im, hmlook, _, _⟩, _⟩ := hst1
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih (table, count + 1) hinv1
      refine ⟨by simp [hl], by simp [hm], by rw [hc]; simp; omega, hi, hp, fun j hj hj' => ?_⟩
      cases j with
      | zero =>
        have hlt := (hinv.1 m e.1 e.2 (List.mem_of_lookup_eq_some hlook)).1
        exact ⟨e.2, hp m e hlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')
    | none =>
      simp only [bankStepIndexed, bankStep, hlook] at hst1 hmono1
      obtain ⟨hinv1, ⟨im, hmlook, _, _⟩, _⟩ := hst1
      obtain ⟨hl, hm, hc, hi, hp, hg⟩ := ih ((m, (vals.getD count fallback, count)) :: table,
        count + 1) hinv1
      refine ⟨by rw [List.length_cons, List.length_cons, hl],
        by rw [List.map_cons, hm], by rw [hc]; simp; omega, hi,
        fun q e h => hp q e (hmono1 q e h), fun j hj hj' => ?_⟩
      cases j with
      | zero => exact ⟨im, hp m _ hmlook, by rw [hc]; omega⟩
      | succ j => exact hg j (by simpa using hj) (by simpa using hj')

private theorem interpret_bankStep_runCore {Val : Type} (N : ℕ) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (FSpec P d) (Forgery P d)) :
    (OracleComp.interpret (bankStepHandler proj fallback vals)
        (runCore P d N α prog)).run ([], 0) =
      let ⟨⟨forged, signed⟩, st⟩ := P.runBankedForge d α proj fallback vals prog [] [] 0
      if forged.ms.length ≤ N then
        let h := (OracleComp.interpret (bankStepHandler proj fallback vals)
          (hashAll P d forged.ms)).run st
        (⟨forged, signed, h.1⟩, h.2)
      else (⟨forged, signed, []⟩, st) := by
  simp only [runCore, StateT.run_bind, interpret_bind,
    P.runBankedForge_eq_interpret_blsRunCore_forge]
  change (match P.runBankedForge d α proj fallback vals prog [] [] 0 with
    | ((forged, signed), st) =>
      (OracleComp.interpret (bankStepHandler proj fallback vals)
        (if forged.ms.length ≤ N then
          hashAll P d forged.ms >>= fun hs => pure (CoreOut.mk forged signed hs)
        else pure (CoreOut.mk forged signed []))).run st) = _
  rcases P.runBankedForge d α proj fallback vals prog [] [] 0 with ⟨⟨forged, signed⟩, st⟩
  by_cases h : forged.ms.length ≤ N <;> simp only [h, ↓reduceIte, interp_norm] <;> rfl

private theorem mul_bind_apply_le {α β : Type} (c : ℝ≥0∞) (p : PMF α) (f g : α → PMF β) (y : β)
    (h : ∀ x, c * f x y ≤ g x y) : c * (p.bind f) y ≤ (p.bind g) y := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) zero_le

private theorem findIdx_fresh_spec (pk : P.G₁.Carrier d) (pks : List (P.G₁.Carrier d))
    (ms signed : List (List Bool)) (hf : AggregateSignature.asigFresh pk pks ms signed = true) :
    let j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
    j < pks.length ∧ j < ms.length ∧ (∀ hj : j < pks.length, pks[j] = pk) ∧
      (∀ hj' : j < ms.length, ms[j] ∉ signed) := by
  rw [AggregateSignature.asigFresh_eq_true_iff] at hf
  obtain ⟨hlen, j₀, _, hj₀', hpk₀, hm₀⟩ := hf
  have hex : ∃ p ∈ pks.zip ms, decide (p.1 = pk ∧ p.2 ∉ signed) = true :=
    ⟨(pks[j₀], ms[j₀]), List.mem_iff_getElem.mpr ⟨j₀, by simp [hlen, hj₀'], by simp⟩,
      by simp [hpk₀, hm₀]⟩
  set j := (pks.zip ms).findIdx fun p => decide (p.1 = pk ∧ p.2 ∉ signed)
  have hjz : j < (pks.zip ms).length := List.findIdx_lt_length.mpr hex
  have hjpk : j < pks.length := by
    simp only [List.length_zip, hlen, min_self] at hjz
    omega
  have hp : decide ((pks.zip ms)[j].1 = pk ∧ (pks.zip ms)[j].2 ∉ signed) = true :=
    List.findIdx_getElem (w := hjz)
  simp only [List.getElem_zip, decide_eq_true_eq] at hp
  exact ⟨hjpk, by omega, fun _ => hp.1, fun _ => hp.2⟩

private theorem mem_eraseIdx_of_ne {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hne : i ≠ j) : l[i] ∈ l.eraseIdx j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons _ _ ih =>
    cases j with
    | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ _ => exact List.getElem_mem _
    | succ _ =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ _ => exact List.mem_cons_of_mem _ (ih (by simpa using hi) (by omega))

private theorem notMem_eraseIdx_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {j : ℕ} (hj : j < l.length) : l[j] ∉ l.eraseIdx j := by
  induction l generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero => exact hnd.1
    | succ _ =>
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ, List.mem_cons, not_or]
      exact ⟨fun h => hnd.1 (h ▸ List.getElem_mem _), ih hnd.2 (by simpa using hj)⟩

private def distinctRes (N K : ℕ) (A : Forger P d) (α : ZMod (P.G₀.order d)) (s : A.Coins)
    (hs : Fin K → P.G₀.Carrier d) : CoreOut P d × (BankTable (P.G₀.Carrier d) × ℕ) :=
  (OracleComp.interpret (bankStepHandler id 0 (List.ofFn hs))
    (runCore P d N α (A.forge (α • P.G₁.generator d) s))).run ([], 0)

private def distinctJStar (N K : ℕ) (A : Forger P d) (α : ZMod (P.G₀.order d)) (s : A.Coins)
    (hs : Fin K → P.G₀.Carrier d) : ℕ :=
  let out := (distinctRes P d N K A α s hs).1
  (out.forged.pks.zip out.forged.ms).findIdx
    fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ out.signed)

private def distinctAvoid (N K : ℕ) (A : Forger P d) (α : ZMod (P.G₀.order d)) (s : A.Coins)
    (hs : Fin K → P.G₀.Carrier d) : Finset (Fin K) :=
  let ⟨out, table, _⟩ := distinctRes P d N K A α s hs
  ((out.signed ++ out.forged.ms.eraseIdx (distinctJStar P d N K A α s hs)).filterMap fun m =>
    (table.lookup m).bind fun e => if h : e.2 < K then some ⟨e.2, h⟩ else none).toFinset

private def distinctIdx (N K : ℕ) (hK : 0 < K) (A : Forger P d) (α : ZMod (P.G₀.order d))
    (s : A.Coins) (hs : Fin K → P.G₀.Carrier d) : Fin K :=
  let ⟨out, table, _⟩ := distinctRes P d N K A α s hs
  match table.lookup (out.forged.ms.getD (distinctJStar P d N K A α s hs) []) with
  | some e => if h : e.2 < K then ⟨e.2, h⟩ else ⟨0, hK⟩
  | none => ⟨0, hK⟩

private noncomputable def bankedResult (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (N K : ℕ) (A : Forger P d) (α β : ZMod (P.G₀.order d)) (s : A.Coins)
    (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
  let ⟨out, st⟩ := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
    (β • P.G₀.generator d) samples) (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
  bankedReductionFinish P d ψ N (α • P.G₀.generator d) samples out st

private theorem wonPred_ms_length_le {N : ℕ} {α : ZMod (P.G₀.order d)} {out : CoreOut P d}
    (hwon : wonPred P d N α out = true) :
    out.forged.pks.length = out.forged.ms.length ∧ out.forged.ms.length ≤ N := by
  simp only [wonPred, Bool.and_eq_true, decide_eq_true_eq] at hwon
  have hlen := ((AggregateSignature.asigFresh_eq_true_iff _ _ _ _).mp hwon.1.2).1
  exact ⟨hlen, hlen ▸ hwon.1.1.1⟩

private theorem distinctGame_eq_presampled [Fintype (P.G₀.Carrier d)]
    {N Qs Qro : ℕ} (A : Forger P d) (hA : A.CallBounded Qs Qro) :
    distinctGame P d N A =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        A.coins.bind fun s =>
          (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) (Qs + Qro + N)).map fun hs =>
            wonPred P d N α (distinctRes P d N (Qs + Qro + N) A α s hs).1 := by
  unfold distinctGame
  simp only [pmf_norm]
  peel_binds α s
  have hcore := run_interpret_runCore P d N α (A.forge (α • P.G₁.generator d) s) []
  simp only [pmf_norm] at hcore
  change ((interpret (handler (P.blsTypedROMScheme d) α)
      (A.forge (α • P.G₁.generator d) s)).run ([], [])).bind (fun ⟨forged, cache, signed⟩ =>
    ((interpret (oracle (P.G₀.Carrier d)) (hashAll P d forged.ms)).run cache).bind fun hs =>
      PMF.pure (wonPred P d N α ⟨forged, signed, hs.1⟩)) = _
  rw [← hcore]
  simpa only [distinctRes, pmf_norm] using congrArg (PMF.map (wonPred P d N α))
    (run_interpret_oracle_map_fst_eq_iid_bankStep 0
      (isQueryBounded_runCore P d N α
        (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2))

private theorem bankInv_nil {Val : Type} (fallback : Val) (vals : List Val) :
    BankInv fallback vals [] 0 :=
  ⟨by simp, by simp⟩

private theorem distinct_marked_event {N Qs Qro K : ℕ} (hN : 1 ≤ N) (hK : Qs + Qro + N ≤ K)
    (hKpos : 0 < K) (A : Forger P d) (hA : A.CallBounded Qs Qro)
    (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d)
    (hwon : wonPred P d N α (distinctRes P d N K A α s hs).1 = true) :
    distinctIdx P d N K hKpos A α s hs ∉ distinctAvoid P d N K A α s hs ∧
      (distinctAvoid P d N K A α s hs).card + 1 ≤ Qs + N := by
  have hcore := interpret_bankStep_runCore P d N α id (0 : P.G₀.Carrier d) (List.ofFn hs)
    (A.forge (α • P.G₁.generator d) s)
  rcases hfr : P.runBankedForge d α id (0 : P.G₀.Carrier d) (List.ofFn hs)
    (A.forge (α • P.G₁.generator d) s) [] [] 0 with ⟨⟨forged, signed⟩, tab, cnt⟩
  have ⟨hs_le, hcnt_le, hinv0⟩ := hfr ▸ P.runBankedForge_bounds d α id (0 : P.G₀.Carrier d)
    (List.ofFn hs) (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0
    (bankInv_nil _ _)
  rw [hfr] at hcore
  dsimp only at hcore
  simp only [List.length_nil, Nat.zero_add] at hs_le hcnt_le
  have hwon' : wonPred P d N α (if forged.ms.length ≤ N then
      ⟨forged, signed, ((interpret (bankStepHandler id 0 (List.ofFn hs))
        (hashAll P d forged.ms)).run (tab, cnt)).1⟩ else ⟨forged, signed, []⟩) = true := by
    simpa [distinctRes, hcore, apply_ite Prod.fst] using hwon
  have hmsN : forged.ms.length ≤ N := by
    simpa [apply_ite CoreOut.forged] using (wonPred_ms_length_le P d hwon').2
  simp only [hmsN, ↓reduceIte] at hcore hwon'
  simp only [wonPred, Bool.and_eq_true, decide_eq_true_eq] at hwon'
  obtain ⟨⟨⟨_, hnd⟩, hfresh⟩, _⟩ := hwon'
  obtain ⟨hel, _, hhcnt, hhinv, _, hhget⟩ :=
    bankStep_hashAll_spec P d id (0 : P.G₀.Carrier d) (List.ofFn hs) forged.ms (tab, cnt) hinv0
  set hres := (OracleComp.interpret (bankStepHandler id 0 (List.ofFn hs))
    (hashAll P d forged.ms)).run (tab, cnt)
  have hjs := findIdx_fresh_spec P d (α • P.G₁.generator d) forged.pks forged.ms signed hfresh
  set j := (forged.pks.zip forged.ms).findIdx
    fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ signed)
  obtain ⟨iStar, hlookStar, hiStar_lt⟩ := hhget j hjs.2.1 (hel.symm ▸ hjs.2.1)
  have hiK : iStar < K := by omega
  have hres_eq : distinctRes P d N K A α s hs = (⟨forged, signed, hres.1⟩, hres.2) := hcore
  have hj_eq : distinctJStar P d N K A α s hs = j := by simp [distinctJStar, hres_eq, j]
  have hidx_eq : distinctIdx P d N K hKpos A α s hs = ⟨iStar, hiK⟩ := by
    simp only [distinctIdx, hres_eq, hj_eq]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjs.2.1, Option.getD_some, hlookStar]
    simp [hiK]
  refine ⟨fun hmem => ?_, ?_⟩
  · simp only [distinctAvoid, hres_eq, hj_eq, List.mem_toFinset, List.mem_filterMap] at hmem
    obtain ⟨m, hm_list, hm_eq⟩ := hmem
    cases hml : hres.2.1.lookup m with
    | none => simp [hml] at hm_eq
    | some em =>
      simp only [hml, Option.bind_some] at hm_eq
      split_ifs at hm_eq with hmK
      have hi : em.2 = iStar := by
        simpa only [hidx_eq] using congrArg Fin.val (Option.some.inj hm_eq)
      rw [hhinv.2 m em.1 _ _ iStar (hi ▸ hml) hlookStar] at hm_list
      exact (List.mem_append.mp hm_list).elim (hjs.2.2.2 hjs.2.1)
        (notMem_eraseIdx_of_nodup hnd hjs.2.1)
  · have hcard : (distinctAvoid P d N K A α s hs).card ≤ Qs + (N - 1) := by
      simp only [distinctAvoid, hres_eq, hj_eq]
      refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans ?_)
      rw [List.length_append, List.length_eraseIdx_of_lt hjs.2.1]
      omega
    omega

private theorem distinct_pointwise_extract
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N Qs Qro K : ℕ} (hK : Qs + Qro + N ≤ K)
    (hKpos : 0 < K) (A : Forger P d) (hA : A.CallBounded Qs Qro)
    (α β : ZMod (P.G₀.order d)) (s : A.Coins)
    (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d))
    (hwon : wonPred P d N α (distinctRes P d N K A α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))).1 = true)
    (hcsStar : cs (distinctIdx P d N K hKpos A α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i))) = true)
    (hcsR : ∀ i ∈ distinctAvoid P d N K A α s
      (fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)), cs i = false) :
    bankedResult P d ψ N K A α β s cs rhos = (α * β) • P.G₀.generator d := by
  let proj := P.coronSampleElem d (β • P.G₀.generator d)
  let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
  let hs : Fin K → P.G₀.Carrier d := fun i => proj (cs i, rhos i)
  have hrel := interpret_bankStepHandler_map proj (false, 0) samples
    (runCore P d N α (A.forge (α • P.G₁.generator d) s)) [] 0
  simp only [show proj (false, 0) = 0 by simp [proj, coronSampleElem], List.map_nil,
    show samples.map proj = List.ofFn hs by simp [samples, hs, List.map_ofFn, Function.comp_def]]
    at hrel
  rw [interpret_bankStep_runCore P d N α proj (false, 0) samples] at hrel
  rcases hfr : P.runBankedForge d α proj (false, 0) samples
    (A.forge (α • P.G₁.generator d) s) [] [] 0 with ⟨⟨forged, signed⟩, tab, cnt⟩
  have ⟨_, hcnt_le, hinv1⟩ := hfr ▸ P.runBankedForge_bounds d α proj (false, 0) samples
    (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0 (bankInv_nil _ _)
  rw [hfr] at hrel
  dsimp only at hrel
  have hms_ok : forged.pks.length = forged.ms.length ∧ forged.ms.length ≤ N := by
    have hwon' : wonPred P d N α (distinctRes P d N K A α s hs).1 = true := hwon
    rw [distinctRes, hrel] at hwon'
    split_ifs at hwon' <;> exact wonPred_ms_length_le P d hwon'
  simp only [hms_ok.2, ↓reduceIte] at hrel
  rcases hres_eq : (OracleComp.interpret (bankStepHandler proj (false, 0) samples)
    (hashAll P d forged.ms)).run (tab, cnt) with ⟨hvals, htab, hcnt⟩
  rw [hres_eq] at hrel
  set entries := bankedLookupList P d samples forged.ms (tab, cnt)
  have hspec := bankStep_hashAll_spec P d proj (false, 0) samples forged.ms (tab, cnt) hinv1
  rw [hres_eq, bankLookupList_eq_banked] at hspec
  dsimp only at hspec
  obtain ⟨hent_len, hmap_h, hhcnt, hhinv, hhpres, hent_get⟩ := hspec
  change entries.length = forged.ms.length at hent_len
  change wonPred P d N α (distinctRes P d N K A α s hs).1 = true at hwon
  simp only [distinctRes, hrel, wonPred, Bool.and_eq_true, decide_eq_true_eq] at hwon
  obtain ⟨⟨⟨_, _⟩, hfresh⟩, hver⟩ := hwon
  have hjs := findIdx_fresh_spec P d (α • P.G₁.generator d) forged.pks forged.ms signed hfresh
  set j := (forged.pks.zip forged.ms).findIdx
    fun p => decide (p.1 = α • P.G₁.generator d ∧ p.2 ∉ signed)
  have hj_eq : distinctJStar P d N K A α s hs = j := by simp [distinctJStar, distinctRes, hrel, j]
  have hcoin : ∀ m c ρ i, htab.lookup m = some ((c, ρ), i) →
      ∃ hi : i < K, c = cs ⟨i, hi⟩ ∧
        (htab.map fun e => (e.1, Prod.map proj id e.2)).lookup m =
          some (proj (c, ρ), i) := fun m c ρ i hlk => by
    have ⟨hlt, hv⟩ := hhinv.1 m (c, ρ) i (List.mem_of_lookup_eq_some hlk)
    have hiK : i < K := by omega
    exact ⟨hiK, (Prod.mk.inj (hv.trans (List.getD_ofFn_of_lt _ hiK _))).1,
      (List.lookup_map_snd _ _ m).trans (by simp [hlk])⟩
  have havoid_mem : ∀ m c ρ i, m ∈ signed ++ forged.ms.eraseIdx j →
      htab.lookup m = some ((c, ρ), i) → c = false := fun m c ρ i hm hlk => by
    obtain ⟨hiK, hc_eq, hlm⟩ := hcoin m c ρ i hlk
    exact hc_eq.trans (hcsR ⟨i, hiK⟩ (by
      change ⟨i, hiK⟩ ∈ distinctAvoid P d N K A α s hs
      simp only [distinctAvoid, distinctRes, hrel, hj_eq, List.mem_toFinset, List.mem_filterMap]
      exact ⟨m, hm, by simp [hlm, hiK]⟩))
  have hstep := P.blsBankedReductionStep_eq_runBankedForge d α β samples
    (A.forge (α • P.G₁.generator d) s) [] [] 0
  simp only [proj] at hfr
  simp only [hfr] at hstep
  specialize hstep fun m hm c ρ i hlk =>
    havoid_mem m c ρ i (List.mem_append_left _ hm) (hhpres m _ hlk)
  unfold bankedResult
  dsimp only [samples] at hstep ⊢
  rw [hstep]
  simp only [bankedReductionFinish, Bool.false_eq_true, ↓reduceIte, hms_ok, and_self]
  have hent_true : (entries[j]'(hent_len.symm ▸ hjs.2.1)).1 = true := by
    obtain ⟨slot, hslook, _⟩ := hent_get j hjs.2.1 (hent_len.symm ▸ hjs.2.1)
    obtain ⟨hsK, hc_eq, hlm⟩ := hcoin _ _ _ _ hslook
    have hidx_eq : distinctIdx P d N K hKpos A α s hs = ⟨slot, hsK⟩ := by
      simp only [distinctIdx, distinctRes, hrel, hj_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hjs.2.1, Option.getD_some, hlm, hsK, ↓reduceDIte]
    exact hc_eq.trans (hidx_eq ▸ hcsStar)
  have hent_false : ∀ (i : ℕ) (hi : i < entries.length),
      some j ≠ some i → entries[i].1 = false := fun i hi hne => by
    obtain ⟨slot, hslook, _⟩ := hent_get i (by omega) hi
    exact havoid_mem _ _ _ _ (List.mem_append_right _
      (mem_eraseIdx_of_ne forged.ms (by omega) (by simpa [eq_comm] using hne))) hslook
  apply P.pair_right_generator_injective d
  dsimp only
  rw [map_sub, LinearMap.sub_apply, hver.2, hmap_h, List.zipWith_map_left]
  simpa [entries] using pair_sub_banked_eq P d ψ hψ α β entries forged.pks (some j) (by omega)
    (fun | _, rfl => ⟨hjs.1, hjs.2.2.1 hjs.1, hent_true⟩) hent_false

/-- **Intermediate fixed-group typed ROM step (distinct-message BGLS to co-CDH, arbitrary coin)**
(after [BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): not an asymptotic
word-level security theorem (`bankedReduction` lacks a word-level `IsPPT` certificate; tracked in
#5293 and #5739). For any `1 ≤ N`, call-bounded aggregate forger `A` (`Qs` signing calls, `Qro`
hash calls), `ZMod q`-linear pairing homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀`, and
coin with `(coin true).toReal = a⁻¹` and `Qs + N ≤ a`, the distinct-message forging probability is
at most `2.72 * a` times the co-CDH success probability of `bankedReduction`. -/
theorem succProbability_distinctGame_le_of_banked [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} (hN : 1 ≤ N) (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) (coin : PMF Bool) {a : ℝ}
    (hcoin : (coin true).toReal = a⁻¹) (ha : (Qs + N : ℝ) ≤ a) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  set K := Qs + Qro + N
  have hKpos : 0 < K := by omega
  have ha_pos : 0 < a := by cast_linarith
  let U := PMF.uniformOfFintype (P.G₀.Carrier d)
  let UZ := PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let good α s hs (cs : Fin K → Bool) : Bool :=
    wonPred P d N α (distinctRes P d N K A α s hs).1 &&
      decide (cs (distinctIdx P d N K hKpos A α s hs) = true ∧
        ∀ i ∈ distinctAvoid P d N K A α s hs, cs i = false)
  let E_R : Game := UZ.bind fun α => UZ.bind fun β =>
    (bankedReduction P d ψ N A K coin (α • P.G₀.generator d) (α • P.G₁.generator d)
      (β • P.G₀.generator d)).map fun z => decide (z = (α * β) • P.G₀.generator d)
  have henn : ENNReal.ofReal (1 / (2.72 * a)) * (distinctGame P d N A) true ≤ E_R true := by
    rw [distinctGame_eq_presampled P d A hA]
    dsimp only [E_R, bankedReduction, UZ]
    simp only [pmf_norm]
    refine mul_bind_apply_le _ _ _ _ true fun α => ?_
    rw [← PMF.bind_const UZ (A.coins.bind _)]
    refine mul_bind_apply_le _ _ _ _ true fun β => mul_bind_apply_le _ _ _ _ true fun s => ?_
    let proj := P.coronSampleElem d (β • P.G₀.generator d)
    calc ENNReal.ofReal (1 / (2.72 * a)) *
            ((PMF.iid U K).map fun hs => wonPred P d N α (distinctRes P d N K A α s hs).1) true
        ≤ ((PMF.iid U K).bind fun hs => (PMF.iid coin K).map (good α s hs)) true := by
          rw [PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun hs => ?_
          cases hwon : wonPred P d N α (distinctRes P d N K A α s hs).1 with
          | false => simp
          | true =>
            obtain ⟨hnot, hcard⟩ :=
              distinct_marked_event (K := K) P d hN le_rfl hKpos A hA α s hs hwon
            have hcl := Cslib.Probability.PMF.one_div_le_toOuterMeasure_iid_marked coin hcoin
              (distinctAvoid P d N K A α s hs) (by cast_linarith) hnot
            simp only [↓reduceIte]
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_of_le_toReal hcl).trans_eq ?_)
              zero_le
            rw [PMF.map_apply, PMF.toOuterMeasure_apply]
            exact tsum_congr fun cs => by
              simp only [Set.indicator_apply, Set.mem_ofPred_eq, good, hwon, Bool.true_and,
                eq_comm (a := true), decide_eq_true_eq]
      _ ≤ _ := by
          rw [show ((PMF.iid U K).bind fun hs => (PMF.iid coin K).map (good α s hs)) =
              ((PMF.iid coin K).bind fun cs => (PMF.iid U K).map fun hs => good α s hs cs) by
            pmf_swap, PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun cs => mul_le_mul_of_nonneg_left ?_ zero_le
          have hiid : (PMF.iid UZ K).map (fun rhos i => proj (cs i, rhos i)) = PMF.iid U K := by
            rw [← PMF.piFin_const,
              ← PMF.piFin_map (fun _ : Fin K => UZ) (fun i ρ => proj (cs i, ρ))]
            simp only [UZ, U, proj, P.map_coronSampleElem_uniform, PMF.piFin_const]
          rw [← hiid, PMF.map_comp, PMF.map_apply, PMF.map_apply]
          refine tsum_le_tsum fun rhos => ?_
          by_cases hp : good α s (fun i => proj (cs i, rhos i)) cs = true
          · simp only [Function.comp_apply, hp, ↓reduceIte]
            simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hp
            have hex := distinct_pointwise_extract (K := K) P d ψ hψ le_rfl hKpos A hA α β s cs
              rhos hp.1 hp.2.1 hp.2.2
            simp only [bankedResult] at hex
            simpa only [hex, decide_true, ↓reduceIte] using (le_rfl : (PMF.iid UZ K) rhos ≤ _)
          · simp [hp]
  have hreal := ENNReal.toReal_mono (E_R.apply_ne_top true) henn
  ennreal_to_real at hreal
  rw [Game.coe_succProbability, Game.coe_succProbability]
  have hpos : 0 < 2.72 * a := by positivity
  calc ((distinctGame P d N A) true).toReal
      = (2.72 * a) * ((1 / (2.72 * a)) * ((distinctGame P d N A) true).toReal) := by field_simp
    _ ≤ (2.72 * a) * (E_R true).toReal := mul_le_mul_of_nonneg_left hreal hpos.le

/-- **Intermediate fixed-group typed ROM step (distinct-message BGLS to co-CDH, no KOSK)**
(after [BonehGentryLynnShacham2003]; [BonehShoup2023], Section 15.5.2): not an asymptotic
word-level security theorem (`bankedReduction` lacks a word-level `IsPPT` certificate; tracked in
#5293 and #5739). For any nonzero `N`, pairing homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` with
`ψ g₁ = g₀`, and call-bounded aggregate forger `A` (`Qs` signing queries, `Qro` hash queries),
`Game.succProbability (distinctGame P d N A)` is at most `2.72 * (Qs + N)` times the co-CDH success
probability of `bankedReduction` with coin probability `1 / (Qs + N)`. -/
theorem succProbability_distinctGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ψ (P.G₁.generator d) = P.G₀.generator d) {N : ℕ} [NeZero N] (A : Forger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (distinctGame P d N A) : ℝ) ≤
      2.72 * (Qs + N : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← bankedReduction P d ψ N A (Qs + Qro + N)
          ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  have hN : 1 ≤ N := NeZero.one_le
  refine succProbability_distinctGame_le_of_banked P d ψ hψ hN A hA
    ((PMF.uniformOfFintype (Fin (Qs + N))).map fun i => decide (i.val = 0))
    (a := (Qs + N : ℝ)) ?_ le_rfl
  rw [PMF.map_apply, tsum_eq_single (⟨0, by omega⟩ : Fin (Qs + N))]
  · rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp only [decide_true, ↓reduceIte, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast, Nat.cast_add]
  · intro i hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]

end DistinctMessage

end Cslib.Crypto.BGLS
