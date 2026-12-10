/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identical-Until-Bad Hitting Invariance and One-Round Heavy-Query Attack

This module establishes hitting-probability invariance for random-oracle completions via
`Cslib.ProbOracleComp.IdenticalUntilBad.of_flag` and `bad_eq`
(`eager_complete_hit_eq_of_agree_outside`), and applies it to prove the Layer 2 one-round
(`rounds = 2`) key-recovery bound (`heavyQueryEve_oneRound_success_ge`) and Markov-truncated
`ProbOracleComp.IsQueryBounded` attack (`heavyQueryEve_oneRound_truncated_attack`), stepping toward
the general multi-round separation attacks tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735. Citations to
`[ImpagliazzoRudich1989]` and `[BarakMahmoody2009]` reflect bibliographic metadata only
(`references.bib`).

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eager_complete_hit_eq_of_agree_outside`:
  hitting invariance for programs querying a completed random oracle agreeing outside `S`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.`
  `heavyQueryEve_oneRound_real_intersection_le`:
  one-round (`rounds = 2`) real-intersection bound `≤ P.partyBudget true * δ`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_oneRound_success_ge`:
  key recovery `Pr[k_E = k_B] ≥ P.agreementProb - P.totalBudget * δ` for any 2-turn protocol.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_oneRound_truncated_attack`:
  Markov-truncated `IsQueryBounded` one-round eavesdropper with error `≤ ε` against
  `P.agreementProb`.

## References

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Identical-Until-Bad Hitting Invariance -/

/-- Overlay cache `c` on top of a fixed base cache `E_base`. -/
private def roOverlayCache (E_base c : ROCache Query Digest) : ROCache Query Digest :=
  fun x => (c x).or (E_base x)

/-- Lazy random-oracle handler over base cache `E_base` latching `true` on hitting `S`. -/
private noncomputable def roHitOverlayHandler [Fintype Digest] [Nonempty Digest]
    [DecidableEq Query] (E_base : ROCache Query Digest) (S : Finset Query) :
    (q : Query) → StateT (ROCache Query Digest × Bool) PMF Digest :=
  fun q ⟨c, hit⟩ =>
    let hit' := hit || decide (q ∈ S)
    match roOverlayCache E_base c q with
    | some d => PMF.pure (d, (c, hit'))
    | none => (PMF.uniformOfFintype Digest).map fun d =>
        (d, (Function.update c q (some d), hit'))

/-- Two overlay handlers whose base caches agree outside `S` are `ProbOracleComp.IdenticalUntilBad`
for `FlagBad`. -/
private theorem roHitOverlay_identicalUntilBad [Fintype Digest] [Nonempty Digest]
    [DecidableEq Query] (E₁ E₂ : ROCache Query Digest) (S : Finset Query)
    (hagree : ∀ q, q ∉ S → E₁ q = E₂ q) :
    ProbOracleComp.IdenticalUntilBad (roHitOverlayHandler E₁ S) (roHitOverlayHandler E₂ S)
      OracleComp.FlagBad := by
  have hmono (E : ROCache Query Digest) :
      OracleComp.IsFlagMonotone (roHitOverlayHandler E S) := fun q c x hx => by
    dsimp only [roHitOverlayHandler, Bool.true_or] at hx
    cases h : roOverlayCache E c q <;> simp only [h] at hx <;> supp_cases hx <;> rfl
  refine ProbOracleComp.IdenticalUntilBad.of_flag (hmono E₁) (hmono E₂) fun q c a c' => ?_
  by_cases hq : q ∈ S
  · have hzero (E : ROCache Query Digest) :
        roHitOverlayHandler E S q (c, false) (a, (c', false)) = 0 := by
      simp only [roHitOverlayHandler, hq, decide_true, Bool.or_true]
      cases roOverlayCache E c q <;> simp
    exact (hzero E₁).trans (hzero E₂).symm
  · simp [roHitOverlayHandler, roOverlayCache, hagree q hq]

/-- Lazy `RandomOracle.answer` handler tracking whether a query in `S` was made. -/
private noncomputable def roHitLazy [Fintype Digest] [Nonempty Digest] [DecidableEq Query]
    (S : Finset Query) : Query → StateT (ROCache Query Digest × Bool) PMF Digest :=
  fun q ⟨c, hit⟩ =>
    (Cslib.RandomOracle.answer (Function.const Query (PMF.uniformOfFintype Digest)) q c).map
      fun (d, c') => (d, (c', hit || decide (q ∈ S)))

/-- Overlay handler maps onto lazy `RandomOracle.answer` with hitting flag. -/
private theorem roHitOverlay_eq_hitLazy [Fintype Digest] [Nonempty Digest] [DecidableEq Query]
    {α : Type} (E_base : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    (ProbOracleComp.runWith (roHitOverlayHandler E_base S) prog
        (roEmptyCache Query Digest, false)).map (fun (_, _, hit) => hit) =
      (ProbOracleComp.runWith (roHitLazy S) prog (E_base, false)).map
        (fun (_, _, hit) => hit) := by
  have hmap := ProbOracleComp.runWith_map_state (roHitOverlayHandler E_base S) (roHitLazy S)
    (fun (c, hit) => (roOverlayCache E_base c, hit))
    (fun q ⟨c, hit⟩ => by
      simp only [roHitOverlayHandler, roHitLazy]
      cases h : roOverlayCache E_base c q with
      | some d =>
        rw [Cslib.RandomOracle.answer_of_some _ _ _ _ h]
        simp [PMF.pure_map]
      | none =>
        rw [Cslib.RandomOracle.answer_of_none _ _ _ h]
        simp only [Function.const_apply, PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · _) (funext fun d => ?_)
        have hupd : roOverlayCache E_base (Function.update c q (some d)) =
            Function.update (roOverlayCache E_base c) q (some d) := by
          funext z
          rcases eq_or_ne z q with rfl | hne
          · simp [roOverlayCache]
          · simp [roOverlayCache, Function.update_of_ne hne]
        simp [hupd])
    prog (roEmptyCache Query Digest, false)
  have hbase : roOverlayCache E_base (roEmptyCache Query Digest) = E_base := by
    funext x
    simp [roOverlayCache, roEmptyCache]
  dsimp only at hmap
  rw [hbase] at hmap
  simpa [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun (_, _, hit) => hit) hmap

/-- Eager completion from base cache `E_base` hits target set `S` with the exact same probability
as `roHitOverlayHandler E_base S` reaching `hit = true`. -/
private theorem eager_complete_hit_eq_overlay [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] {α : Type}
    (E_base : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ((Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
        E_base).bind fun H =>
      (ProbComp.eval (prog.runLog fun q => pure (H q))).map
        fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) =
    (ProbOracleComp.runWith (roHitOverlayHandler E_base S) prog
      (roEmptyCache Query Digest, false)).map (fun (_, _, hit) => hit) := by
  rw [roHitOverlay_eq_hitLazy]
  let dist : Query → PMF Digest := Function.const Query (PMF.uniformOfFintype Digest)
  let hitEager : Query → StateT ((Query → Digest) × Bool) PMF Digest :=
    fun q ⟨H, hit⟩ => PMF.pure (H q, (H, hit || decide (q ∈ S)))
  let relate : ROCache Query Digest × Bool → PMF ((Query → Digest) × Bool) :=
    fun ⟨c, hit⟩ => (Cslib.RandomOracle.complete dist c).map (·, hit)
  have hsim := ProbOracleComp.runWith_simulation (roHitLazy S) hitEager relate
    (fun q ⟨c, hit⟩ => by
      have h1 := congrArg (PMF.map fun (d, H) => (d, (H, hit || decide (q ∈ S))))
        (Cslib.RandomOracle.answer_complete dist c q)
      simpa only [roHitLazy, dist, hitEager, relate, PMF.map_bind, PMF.bind_map, PMF.map_comp,
        PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using h1)
    prog (E_base, false)
  have hlhs : (((ProbOracleComp.runWith (roHitLazy S) prog (E_base, false)).bind
      fun (a, st) => (relate st).map (a, ·)).map fun (_, _, hit) => hit) =
      (ProbOracleComp.runWith (roHitLazy S) prog (E_base, false)).map
        (fun (_, _, hit) => hit) := by
    rw [PMF.map_bind]
    simp only [relate, PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun ⟨_, c, hit⟩ => PMF.map_const _ hit)
  have hsim' := congrArg (PMF.map fun (_, _, hit) => hit) hsim
  rw [← hlhs, hsim']
  simp only [relate, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState]
  have hlog := ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval ((fun r => (r, s ++ [(q, r)])) <$> pure (H q))) hitEager
    (fun log => (H, decide (∃ x ∈ roLogQueries log, x ∈ S)))
    (fun q log => by
      have hq_iff : (∃ x ∈ roLogQueries (log ++ [(q, H q)]), x ∈ S) ↔
          (∃ x ∈ roLogQueries log, x ∈ S) ∨ q ∈ S := by
        simp only [roLogQueries, List.map_append, List.map_cons, List.map_nil,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          mem_union, mem_singleton]
        exact ⟨fun ⟨x, hx, hxS⟩ => hx.elim (fun h => .inl ⟨x, h, hxS⟩) (fun h => .inr (h ▸ hxS)),
          fun h => h.elim (fun ⟨x, hx, hxS⟩ => ⟨x, .inl hx, hxS⟩) (fun hqS => ⟨q, .inr rfl, hqS⟩)⟩
      by_cases h1 : ∃ x ∈ roLogQueries log, x ∈ S <;> by_cases h2 : q ∈ S <;>
        simp [hitEager, PMF.pure_map, hq_iff, h1, h2])
    prog []
  simpa [PMF.map_comp, Function.comp_def, roLogQueries] using
    (congrArg (PMF.map fun (_, _, hit) => hit) hlog)

/-- **Hitting-Probability Invariance** (via `ProbOracleComp.IdenticalUntilBad.of_flag` / `bad_eq`):
if base caches `E₁` and `E₂` agree outside `S`, then any oracle program `prog` hits `S` with the
exact same probability under `complete E₁` and `complete E₂`. -/
theorem eager_complete_hit_eq_of_agree_outside [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] {α : Type}
    (E₁ E₂ : ROCache Query Digest) (S : Finset Query)
    (hagree : ∀ q, q ∉ S → E₁ q = E₂ q)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ((Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
        E₁).bind fun H =>
      (ProbComp.eval (prog.runLog fun q => pure (H q))).map
        fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) true =
    ((Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest))
        E₂).bind fun H =>
      (ProbComp.eval (prog.runLog fun q => pure (H q))).map
        fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) true := by
  rw [eager_complete_hit_eq_overlay E₁ S prog, eager_complete_hit_eq_overlay E₂ S prog]
  have hbad := (roHitOverlay_identicalUntilBad E₁ E₂ S hagree).bad_eq prog
    (roEmptyCache Query Digest, false)
  have hconv (E : ROCache Query Digest) :
      ((ProbOracleComp.runWith (roHitOverlayHandler E S) prog
        (roEmptyCache Query Digest, false)).map fun (_, _, hit) => hit) true =
      (ProbOracleComp.runWith (roHitOverlayHandler E S) prog
        (roEmptyCache Query Digest, false)).toOuterMeasure
        {x | OracleComp.FlagBad x.2} := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun ⟨a, c, hit⟩ => by
      dsimp only [OracleComp.FlagBad]; by_cases hx : hit = true <;> simp [hx]
  rw [hconv E₁, hconv E₂]; exact hbad

/-! ### One-Round Attack Helper Lemmas -/

/-- Extend a cache `E` with a consistent log `tr`. -/
private def extendCacheByLog [DecidableEq Query]
    (E : ROCache Query Digest) : List (Query × Digest) → ROCache Query Digest
  | [] => E
  | (q, d) :: rest => Function.update (extendCacheByLog E rest) q (some d)

/-- `extendCacheByLog` agrees with `E` outside `roLogQueries tr` and on all `H₀`-consistent
entries already in `E`. -/
private theorem extendCacheByLog_agree_outside [DecidableEq Query]
    (E : ROCache Query Digest) (tr : List (Query × Digest)) (H₀ : Query → Digest)
    (hE : roAgreesCache H₀ E) (htr : roAgreesLog H₀ tr)
    (q : Query) (hq : q ∈ roLogQueries tr → (E q).isSome) :
    extendCacheByLog E tr q = E q := by
  induction tr with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q', d'⟩
    have hrest : roAgreesLog H₀ rest := fun e he => htr e (by simp [he])
    rcases eq_or_ne q q' with rfl | hne
    · simp only [extendCacheByLog, Function.update_self]
      rcases Option.isSome_iff_exists.mp (hq (by simp [roLogQueries])) with ⟨d0, hd0⟩
      rw [hd0, ← hE q d0 hd0, htr (q, d') (by simp)]
    · simp only [extendCacheByLog, Function.update_of_ne hne]
      exact ih hrest fun h => hq (by simp only [roLogQueries, List.map_cons,
        List.toFinset_cons, mem_insert]; exact Or.inr h)

/-- If `H₀` agrees with both `E` and `tr`, then `roAgreesCache H (extendCacheByLog E tr)` holds iff
`roAgreesCache H E ∧ roAgreesLog H tr`. -/
private theorem roAgreesCache_extendCacheByLog_iff [DecidableEq Query]
    (E : ROCache Query Digest) (tr : List (Query × Digest))
    (H₀ H : Query → Digest) (hE : roAgreesCache H₀ E) (htr : roAgreesLog H₀ tr) :
    roAgreesCache H (extendCacheByLog E tr) ↔ roAgreesCache H E ∧ roAgreesLog H tr := by
  induction tr generalizing H with
  | nil => simp [extendCacheByLog, roAgreesLog]
  | cons p rest ih =>
    rcases p with ⟨q', d'⟩
    have hq' : H₀ q' = d' := htr (q', d') (by simp)
    have hrest : roAgreesLog H₀ rest := fun e he => htr e (by simp [he])
    have ihH := ih H hrest
    have ih0 := ih H₀ hrest
    constructor
    · intro h
      have hHq' : H q' = d' := h q' d' (by simp [extendCacheByLog])
      have hsub : roAgreesCache H (extendCacheByLog E rest) := fun y d hy => by
        rcases eq_or_ne y q' with rfl | hne
        · rw [hHq', ← hq', (ih0.mpr ⟨hE, hrest⟩) y d hy]
        · exact h y d (by simpa [extendCacheByLog, Function.update_of_ne hne] using hy)
      obtain ⟨h1, h2⟩ := ihH.mp hsub
      exact ⟨h1, fun e he => (List.mem_cons.mp he).elim (· ▸ hHq') (h2 e)⟩
    · rintro ⟨h1, h2⟩ y d hy
      rcases eq_or_ne y q' with rfl | hne
      · simp only [extendCacheByLog, Function.update_self, Option.some.injEq] at hy
        rw [← hy]; exact h2 (y, d') (by simp)
      · simp only [extendCacheByLog, Function.update_of_ne hne] at hy
        exact (ihH.mpr ⟨h1, fun e he => h2 e (by simp [he])⟩) y d hy

/-- Conditioning uniform oracle `PMF.uniformOfFintype (Query → Digest)` on `roAgreesCache H E`
equals `complete (Function.const Query (PMF.uniformOfFintype Digest)) E`. -/
private theorem uniform_agrees_sum_eq_complete [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (f : (Query → Digest) → ℝ) :
    (∑ H : Query → Digest,
      open Classical in
      if roAgreesCache H E then
        (PMF.uniformOfFintype (Query → Digest) H).toReal * f H else 0) =
    ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
      ∑ H : Query → Digest,
        ((Cslib.RandomOracle.complete
          (Function.const Query (PMF.uniformOfFintype Digest)) E) H).toReal * f H := by
  classical
  have hcompl (H : Query → Digest) :
      Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest)) E H =
        if roAgreesCache H E then
          ((Fintype.card Digest : ℝ≥0∞) ^ (Fintype.card Query - (roCacheDom E).card))⁻¹
        else 0 := by
    rw [Cslib.RandomOracle.complete, PMF.pi_apply]
    dsimp only [Function.const_apply]
    split_ifs with hE
    · rw [← Finset.prod_sdiff (Finset.subset_univ (roCacheDom E))]
      have hdom : ∀ q ∈ roCacheDom E,
          (E q).elim (PMF.uniformOfFintype Digest) PMF.pure (H q) = 1 := fun q hq => by
        cases h : E q with
        | none => simp [roCacheDom, h] at hq
        | some d => simp [hE q d h]
      have hout : ∀ q ∈ Finset.univ \ roCacheDom E,
          (E q).elim (PMF.uniformOfFintype Digest) PMF.pure (H q) =
            (Fintype.card Digest : ℝ≥0∞)⁻¹ := fun q hq => by
        cases h : E q with
        | none => simp [PMF.uniformOfFintype_apply]
        | some d => exact absurd (by simp [roCacheDom, h]) (Finset.mem_sdiff.mp hq).2
      rw [Finset.prod_congr rfl hout, Finset.prod_congr rfl hdom, Finset.prod_const_one, mul_one,
        Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        ENNReal.inv_pow]
    · dsimp only [roAgreesCache] at hE
      push Not at hE
      rcases hE with ⟨q, d, hqd, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hqd, hne])
  rw [roAgreesCache_prob_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [hcompl H]
  by_cases hE : roAgreesCache H E
  · simp only [hE, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun]
    ennreal_to_real
    have hle : (roCacheDom E).card ≤ Fintype.card Query := Finset.card_le_univ _
    have hexp : Fintype.card Query =
        (roCacheDom E).card + (Fintype.card Query - (roCacheDom E).card) := by omega
    rw [hexp, pow_add, Nat.cast_mul, mul_inv, Nat.cast_pow, Nat.cast_pow,
      Nat.add_sub_cancel_left]
    ring
  · simp [hE]

/-- When Alice speaks on turn `0`, every `PartyRun P true` of length `1` other than the idle run
has weight `0`. -/
private theorem oneRound_bobRun_weight_zero (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateB]
    (hk1 : 1 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (T1 : Fin 1 → Msg) (vB1 : PartyRun P true 1 hk1)
    (hne : vB1 ≠ ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩) :
    partyRunWeight P true 1 hk1 T1 vB1 = 0 := by
  have hne_st : vB1.state 0 ≠ P.partyInit true ∨ vB1.state 1 ≠ vB1.state 0 := by
    by_contra hall; push Not at hall; apply hne
    rcases hall with ⟨h0, h1⟩
    cases vB1 with
    | mk st lg =>
      simp only [PartyRun.mk.injEq]
      refine ⟨funext fun i => by fin_cases i <;> [exact h0; exact h1.trans h0], funext fun r => ?_⟩
      have hb0 : P.partyTurnBound true ⟨r.val, lt_of_lt_of_le r.isLt hk1⟩ = 0 := by
        fin_cases r; simp [partyTurnBound, hsp0]
      cases hlr : lg r with
      | mk e hl =>
        rw [hb0] at hl
        simp [BoundedLog.nil, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
  rcases hne_st with h0 | h1
  · simp [partyRunWeight, h0]
  · simp [partyRunWeight, hsp0, h1]

/-- Expand `complete E`-bind hitting probability into a finite sum over `H` (`ENNReal` or `ℝ`). -/
private theorem oneRound_hit_indep_of_vA1 (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    {hk1 : 1 ≤ P.rounds} (E1 : ROCache Query Digest)
    (progB : ProbOracleComp (ROSpec Query Digest) (Msg × P.StateB))
    (vA1 : PartyRun P false 1 hk1) :
    (∑ H : Query → Digest,
      open Classical in
      if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0) =
    ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
      {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal *
      (((Cslib.RandomOracle.complete
          (Function.const Query (PMF.uniformOfFintype Digest)) E1).bind fun H =>
        (ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal := by
  classical
  have hbind : ∀ E, (∑ H, ((Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E) H).toReal *
      (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal) =
      (((Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E).bind fun H =>
        (ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal :=
    fun E => by rw [PMF.bind_apply, tsum_fintype]; ennreal_to_real
  by_cases hex : ∃ H0, roAgreesCache H0 E1 ∧ roAgreesLog H0 vA1.allLog
  · rcases hex with ⟨H0, hH0E, hH0A⟩
    let EA := extendCacheByLog E1 vA1.allLog
    have hiff := fun H => roAgreesCache_extendCacheByLog_iff E1 vA1.allLog H0 H hH0E hH0A
    rw [show {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog} = {H | roAgreesCache H EA} from
      Set.ext fun H => (hiff H).symm]
    have hsum_eq : (∑ H, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0) =
        ∑ H, if roAgreesCache H EA then (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := Finset.sum_congr rfl fun H _ => by simp only [EA, hiff H]
    rw [hsum_eq, uniform_agrees_sum_eq_complete EA]; congr 1
    rw [hbind EA]
    refine congrArg ENNReal.toReal (eager_complete_hit_eq_of_agree_outside EA E1
      (vA1.queries \ roCacheDom E1) (fun q hq => ?_) progB)
    refine extendCacheByLog_agree_outside E1 vA1.allLog H0 hH0E hH0A q fun hmem => ?_
    by_contra hn; exact hq (mem_sdiff.mpr ⟨hmem, by simpa [roCacheDom] using hn⟩)
  · push Not at hex
    have hL0 : (∑ H, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0) = 0 :=
      Finset.sum_eq_zero fun H _ => by
        simp [show ¬ (roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog) from fun h => hex H h.1 h.2]
    have hR0 : ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
        {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      exact Finset.sum_eq_zero fun H _ => by
        simp [show H ∉ {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog} from
          fun h => hex H h.1 h.2]
    rw [hL0, hR0, zero_mul]

/-- Fixed-oracle marginalization of `execPrefix` onto a fixed turn-0 transcript and Alice run. -/
private theorem oneRound_alice_exec_marginal (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (vA1 : PartyRun P false 1 hk1) (H : Query → Digest) :
    (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk1 T = (fun _ => m0) ∧ vA.truncate hk1 le_rfl = vA1 then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vB1 : PartyRun P true 1 hk1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal := by
  classical
  have heq := congrArg (fun p => (p.toOuterMeasure
      {y : (Fin 1 → Msg) × PartyRun P false 1 hk1 × PartyRun P true 1 hk1 |
        let (T1, vA1', _) := y; T1 = (fun _ => m0) ∧ vA1' = vA1}).toReal)
    (map_truncate_execPrefix P hk1 le_rfl H)
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at heq
  simp only [Fintype.sum_prod_type] at heq
  have hR : (∑ T1 : Fin 1 → Msg, ∑ vA1' : PartyRun P false 1 hk1, ∑ vB1 : PartyRun P true 1 hk1,
      if (T1, vA1', vB1) ∈ {y : (Fin 1 → Msg) × PartyRun P false 1 hk1 × PartyRun P true 1 hk1 |
          let (T1, vA1', _) := y; T1 = (fun _ => m0) ∧ vA1' = vA1} then
        (execPrefix P 1 hk1 H (T1, vA1', vB1)).toReal else 0) =
      ∑ vB1 : PartyRun P true 1 hk1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal := by
    rw [Finset.sum_eq_single (fun _ => m0)]
    · rw [Finset.sum_eq_single vA1]
      · exact Finset.sum_congr rfl fun _ _ => by simp
      · intro _ _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro _ _ ht; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]).trans
    (heq.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans hR))

/-- Product decomposition of `realRunWithCacheProb` at prefix length `1`. -/
private theorem oneRound_realRunWithCache_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Finite Msg] [DecidableEq Msg] [Finite P.StateA] [DecidableEq P.StateA]
    [Finite P.StateB] [DecidableEq P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (E1 : ROCache Query Digest)
    (vA1 : PartyRun P false 1 hk1) (vB1 : PartyRun P true 1 hk1) :
    realRunWithCacheProb P 1 hk1 E1 (fun _ => m0) vA1 vB1 =
      (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
      (partyRunWeight P true 1 hk1 (fun _ => m0) vB1).toReal *
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
        {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog ∧ roAgreesLog H vB1.allLog}).toReal := by
  classical
  have := Fintype.ofFinite Msg
  have := Fintype.ofFinite P.StateA
  have := Fintype.ofFinite P.StateB
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq]
  have hsum : (∑ H : Query → Digest, ∑ y : (Fin 1 → Msg) ×
        PartyRun P false 1 hk1 × PartyRun P true 1 hk1,
      if roAgreesCache H E1 ∧ y = (fun _ => m0, vA1, vB1) then
        (fullPrefixLaw P 1 hk1 (H, y)).toReal else 0) =
      ∑ H : Query → Digest, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog ∧
          roAgreesLog H vB1.allLog then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          ((partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
            (partyRunWeight P true 1 hk1 (fun _ => m0) vB1).toReal) else 0 :=
    Finset.sum_congr rfl fun H _ => by
      rw [Finset.sum_eq_single (fun _ => m0, vA1, vB1)]
      · simp only [and_true, fullPrefixLaw,
          Cslib.Probability.PMF.bind_map_prodMk_apply, execPrefix_apply]
        ennreal_to_real
        by_cases hE : roAgreesCache H E1 <;>
          by_cases hA : roAgreesLog H vA1.allLog <;> by_cases hB : roAgreesLog H vB1.allLog <;>
          simp [hE, hA, hB]
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ _) h
  trans ∑ H : Query → Digest, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog ∧
      roAgreesLog H vB1.allLog then (PMF.uniformOfFintype (Query → Digest) H).toReal *
        ((partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
          (partyRunWeight P true 1 hk1 (fun _ => m0) vB1).toReal) else 0
  · convert hsum
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => by split_ifs <;> ring

/-- Marginalize `fullPrefixLaw` over Bob's turn-0 prefixes matching Alice's prefix `vA1`. -/
private theorem oneRound_alice_marginal_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (E1 : ROCache Query Digest)
    (vA1 : PartyRun P false 1 hk1) :
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, _) := x
      open Classical in
      if roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) =
      ∑ vB1 : PartyRun P true 1 hk1, realRunWithCacheProb P 1 hk1 E1 (fun _ => m0) vA1 vB1 := by
  classical
  let μ := fullPrefixLaw P P.rounds le_rfl
  simp only [Fintype.sum_prod_type]
  have hstep1 : (∑ H, ∑ T, ∑ vA, ∑ vB, if roAgreesCache H E1 ∧
        truncateTranscript hk1 T = (fun _ => m0) ∧ vA.truncate hk1 le_rfl = vA1 then
        (μ (H, T, vA, vB)).toReal else 0) =
      ∑ H, if roAgreesCache H E1 then (PMF.uniformOfFintype (Query → Digest) H).toReal *
        ∑ vB1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal else 0 := by
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : roAgreesCache H E1
    · simp only [hH, true_and, ↓reduceIte, ← oneRound_alice_exec_marginal P hk1 m0 vA1 H,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by
          simp only [μ, fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply,
            ENNReal.toReal_mul]
          split_ifs <;> ring
    · simp [hH]
  rw [hstep1, show (∑ H, if roAgreesCache H E1 then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          ∑ vB1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal else 0) =
      ∑ vB1, ∑ H, if roAgreesCache H E1 then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal else 0 by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => by
      by_cases hH : roAgreesCache H E1 <;> simp [hH, Finset.mul_sum]]
  refine Finset.sum_congr rfl fun vB1 _ => ?_
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (fun _ => m0, vA1, vB1)]
  · simp only [Set.mem_ofPred_eq, and_true, fullPrefixLaw,
      Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Marginal turn-0 weight identity for `vA1` under `fullPrefixLaw`. -/
private theorem oneRound_alice_marginal_weight (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (m0 : Msg) (E1 : ROCache Query Digest) (vA1 : PartyRun P false 1 hk1) :
    (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
        {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal =
    ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, _) := x
      open Classical in
      if roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  rw [oneRound_alice_marginal_sum P hk1 m0 E1 vA1]
  let vB0 : PartyRun P true 1 hk1 := ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩
  rw [Finset.sum_eq_single vB0]
  · rw [oneRound_realRunWithCache_eq P hk1 m0 E1 vA1 vB0]
    have hB0_wt : partyRunWeight P true 1 hk1 (fun _ => m0) vB0 = 1 := by
      simp [partyRunWeight, vB0, hsp0]
    have hB0_log : ∀ H, roAgreesLog H vB0.allLog := fun _ => by
      simp [PartyRun.allLog, vB0, BoundedLog.nil, roAgreesLog]
    rw [hB0_wt]
    simp [hB0_log]
  · intro vB1 _ hne
    rw [oneRound_realRunWithCache_eq P hk1 m0 E1 vA1 vB1,
      oneRound_bobRun_weight_zero P hk1 hsp0 _ vB1 hne]
    simp
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Single-step Bob execution hitting probability for `oneRound_exec2_hit_eq`. -/
private theorem oneRound_exec2_step_hit_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (m0 : Msg) (E1 : ROCache Query Digest) (H : Query → Digest)
    (vA1 : PartyRun P false 1 (by omega)) :
    let hk1 : 1 ≤ P.rounds := by omega
    let vB0 : PartyRun P true 1 hk1 := ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun ((m, sB'), raw) =>
        (Fin.snoc (fun _ : Fin 1 => m0) m,
          vA1.snoc vA1.lastState BoundedLog.nil,
          vB0.snoc sB' (if hlen : raw.length ≤ P.partyTurnBound true ⟨1, by omega⟩ then
            ⟨raw, hlen⟩ else BoundedLog.nil))).toOuterMeasure
      {p : (Fin 2 → Msg) × PartyRun P false 2 hk2 × PartyRun P true 2 hk2 |
        let (T2, vA2, vB2) := p
        T2 ⟨0, by omega⟩ = m0 ∧ HasIntersection vA2.queries vB2.queries (roCacheDom E1)}).toReal =
    (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
      decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal := by
  classical
  intro hk1 vB0 progB
  congr 1
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.map_apply]
  refine tsum_congr fun ⟨⟨m, sB'⟩, raw⟩ => ?_
  by_cases hmem : ((m, sB'), raw) ∈ (ProbComp.eval (progB.runLog fun q => pure (H q))).support
  · have hlen : raw.length ≤ P.partyTurnBound true ⟨1, by omega⟩ := by
      simpa [partyTurnBound, hsp1] using
        (P.bobStep_bounded ⟨1, by omega⟩ P.initB [m0] hsp1).length_runLog_le _ _ hmem
    have hqA : (vA1.snoc (hk := hk2) vA1.lastState BoundedLog.nil).queries = vA1.queries := by
      ext x
      simp only [PartyRun.queries, roLogQueries, PartyRun.allLog, PartyRun.snoc,
        List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatMap_map, Fin.snoc_castSucc, Fin.snoc_last, BoundedLog.nil]
    have hqB : (vB0.snoc (hk := hk2) sB' ⟨raw, hlen⟩).queries = roLogQueries raw := by
      ext x
      simp only [PartyRun.queries, roLogQueries, PartyRun.allLog, PartyRun.snoc,
        List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatMap_map, Fin.snoc_castSucc, Fin.snoc_last]
      simp [vB0, BoundedLog.nil]
    have hiff_int : HasIntersection vA1.queries (roLogQueries raw) (roCacheDom E1) ↔
        ∃ q ∈ roLogQueries raw, q ∈ vA1.queries \ roCacheDom E1 := by
      simp only [HasIntersection, mem_sdiff]
      exact ⟨fun ⟨q, h1, h2, h3⟩ => ⟨q, h2, h1, h3⟩, fun ⟨q, h2, h1, h3⟩ => ⟨q, h1, h2, h3⟩⟩
    have hm0 : (Fin.snoc (α := fun _ : Fin 2 => Msg) (fun _ : Fin 1 => m0) m) ⟨0, by omega⟩ =
        m0 := Fin.snoc_castSucc (α := fun _ : Fin 2 => Msg) m (fun _ : Fin 1 => m0) (0 : Fin 1)
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, hlen, ↓reduceDIte,
      hm0, hqA, hqB, true_and, hiff_int]
    by_cases hh : ∃ q ∈ roLogQueries raw, q ∈ vA1.queries \ roCacheDom E1 <;> simp
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]

/-- Generalized fixed-oracle turn-1 hitting factorization at arbitrary `n = 2`. -/
private theorem oneRound_exec2_hit_gen (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Finite Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Finite P.StateB]
    (hk2 : 2 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (m0 : Msg) (E1 : ROCache Query Digest)
    (H : Query → Digest) (n : ℕ) (hn : n ≤ P.rounds) (h2 : n = 2) :
    let hk1 : 1 ≤ P.rounds := by omega
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    ((execPrefix P n hn H).toOuterMeasure
      {p : (Fin n → Msg) × PartyRun P false n hn × PartyRun P true n hn |
        let (T, vA, vB) := p
        T ⟨0, by omega⟩ = m0 ∧ HasIntersection vA.queries vB.queries (roCacheDom E1)}).toReal =
    ∑ vA1 : PartyRun P false 1 hk1, (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
      open Classical in
      if roAgreesLog H vA1.allLog then
        (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0 := by
  classical
  have := Fintype.ofFinite Msg
  have := Fintype.ofFinite P.StateB
  subst h2
  intro hk1 progB
  rw [execPrefix, PMF.toOuterMeasure_bind_apply, tsum_fintype]
  ennreal_to_real
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => m0)]
  · refine Finset.sum_congr rfl fun vA1 _ => ?_
    let vB0 : PartyRun P true 1 hk1 := ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩
    have hbobStep (sp : Bool) (hsp : sp = true) :
        ((ProbComp.eval ((P.partyStep sp ⟨1, hn⟩ (activeState vA1 vB0 sp) [m0]).runLog
            fun q => pure (H q))).map
            (fun (((m, s'), raw) : (Msg × P.partyState sp) × List (Query × Digest)) =>
              (Fin.snoc (α := fun _ : Fin 2 => Msg) (fun _ : Fin 1 => m0) m,
                extendRuns vA1 vB0 sp s'
                  (if hlen : raw.length ≤ P.partyTurnBound sp ⟨1, hn⟩ then
                    ⟨raw, hlen⟩ else BoundedLog.nil)))) =
        ((ProbComp.eval (progB.runLog fun q => pure (H q))).map
            (fun (((m, sB'), raw) : (Msg × P.StateB) × List (Query × Digest)) =>
              (Fin.snoc (α := fun _ : Fin 2 => Msg) (fun _ : Fin 1 => m0) m,
                vA1.snoc vA1.lastState BoundedLog.nil,
                vB0.snoc sB' (if hlen : raw.length ≤ P.partyTurnBound true ⟨1, hn⟩ then
                  ⟨raw, hlen⟩ else BoundedLog.nil)))) := by
      subst hsp
      simp [extendRuns, activeState, PartyRun.lastState, partyStep, vB0, progB]
    rw [Finset.sum_eq_single vB0]
    · have hB0_wt : partyRunWeight P true 1 hk1 (fun _ => m0) vB0 = 1 := by
        simp [partyRunWeight, vB0, hsp0]
      have hB0_log : roAgreesLog H vB0.allLog := by
        simp [PartyRun.allLog, vB0, BoundedLog.nil, roAgreesLog]
      rw [execPrefix_apply P 1 hk1 H (fun _ => m0) vA1 vB0, hB0_wt, mul_one]
      by_cases hAgA : roAgreesLog H vA1.allLog
      · simp only [hAgA, hB0_log, and_self, ↓reduceIte, one_mul]
        have hList : List.ofFn (fun _ : Fin 1 => m0) = [m0] := rfl
        rw [hList, hbobStep _ hsp1]
        exact congrArg (_ * ·) (oneRound_exec2_step_hit_eq P hk2 hsp1 m0 E1 H vA1)
      · simp [hAgA]
    · intro vB1 _ hne
      rw [execPrefix_apply, oneRound_bobRun_weight_zero P hk1 hsp0 _ vB1 hne]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro T1 _ hne
    have hmne : T1 0 ≠ m0 := fun h => hne (funext fun i => by fin_cases i; exact h)
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp only [hsp1, extendRuns, mul_eq_zero, ENNReal.toReal_eq_zero_iff]
    right
    left
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro p hp hmem
    simp only [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨_, _, rfl⟩
    exact hmne (by simpa [Fin.snoc_castSucc] using hmem.1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Pointwise fixed-oracle factorization of the turn-1 hitting event when `P.rounds = 2`. -/
private theorem oneRound_exec2_hit_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Finite Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Finite P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (m0 : Msg) (E1 : ROCache Query Digest)
    (H : Query → Digest) :
    let hk1 : 1 ≤ P.rounds := by omega
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    ((execPrefix P P.rounds le_rfl H).toOuterMeasure
      {p : (Fin P.rounds → Msg) × PartyRun P false P.rounds le_rfl ×
          PartyRun P true P.rounds le_rfl |
        let (T, vA, vB) := p
        T ⟨0, by omega⟩ = m0 ∧ HasIntersection vA.queries vB.queries (roCacheDom E1)}).toReal =
    ∑ vA1 : PartyRun P false 1 hk1, (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
      open Classical in
      if roAgreesLog H vA1.allLog then
        (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0 :=
  oneRound_exec2_hit_gen P (by omega) hsp0 hsp1 m0 E1 H P.rounds le_rfl hR

/-- Marginalized Alice turn-0 query weight is at most `realPrefixQueryProb`. -/
private theorem oneRound_alice_query_sum_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (E1 : ROCache Query Digest) (q : Query) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ vA1 : PartyRun P false 1 hk1, if q ∈ vA1.queries then
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, vA, _) := x
        open Classical in
        if roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0 else 0) ≤
    realPrefixQueryProb P 1 hk1 E1 (fun _ => m0) q := by
  classical
  intro μ
  have hpull : (∑ vA1 : PartyRun P false 1 hk1, if q ∈ vA1.queries then
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, vA, _) := x
        if roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0 else 0) =
      ∑ vA1 : PartyRun P false 1 hk1, ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, vA, _) := x
        if q ∈ vA1.queries then
          if roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
            vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0 else 0 :=
    Finset.sum_congr rfl fun vA1 _ => by by_cases h : q ∈ vA1.queries <;> simp [h]
  rw [hpull, realPrefixQueryProb, Finset.sum_comm]
  refine Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  rw [Finset.sum_eq_single (vA.truncate hk1 le_rfl)]
  · by_cases h1 : q ∈ (vA.truncate hk1 le_rfl).queries
    · by_cases h2 : roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0)
      · simp only [h1, h2.1, h2.2, mem_union,
          PartyRun.truncate_queries_subset hk1 le_rfl vA h1, true_or, and_self, ↓reduceIte, μ]
        exact le_rfl
      · simp only [h1, ↓reduceIte]
        have h2' : ¬ (roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧ True) :=
          fun h => h2 ⟨h.1, h.2.1⟩
        rw [ite_eq_right h2']; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · simp only [h1, ↓reduceIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · intro vA1 _ hne; by_cases hq' : q ∈ vA1.queries <;> simp [hq', Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pointwise union-bound expectation over fixed `(H, m0, E1)` and Bob execution outcome `p`. -/
private theorem oneRound_log_union_bound (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (m0 : Msg) (E1 : ROCache Query Digest) (H : Query → Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E1,
      realPrefixQueryProb P 1 (by omega) E1 (fun _ => m0) q ≤
        δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0))
    (p : (Msg × P.StateB) × List (Query × Digest)) :
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    let μB := ProbComp.eval (progB.runLog fun q => pure (H q))
    (∑ vA1 : PartyRun P false 1 hk1,
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H', T, vA, _) := x
        open Classical in
        if roAgreesCache H' E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0) *
        if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
          (μB p).toReal else 0) ≤
      (μB p).toReal *
        ((P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) := by
  classical
  intro hk1 μ progB μB
  let w : PartyRun P false 1 hk1 → ℝ := fun vA1 =>
    ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H', T, vA, _) := x
      if roAgreesCache H' E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
        vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0
  have hw_nonneg (vA1 : PartyRun P false 1 hk1) : 0 ≤ w vA1 :=
    Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => by
      dsimp only
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  by_cases hmem : p ∈ μB.support
  · have hlen : p.2.length ≤ P.partyBudget true :=
      ((P.bobStep_bounded ⟨1, by omega⟩ P.initB [m0] hsp1).length_runLog_le _ _ hmem).trans
        (by simpa [partyBudget, partyTurnBound, hsp1] using (Finset.single_le_sum
          (f := P.partyTurnBound true) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨1, by omega⟩ : Fin P.rounds))))
    have hcard_p : (roLogQueries p.2 \ roCacheDom E1).card ≤ P.partyBudget true :=
      (Finset.card_le_card Finset.sdiff_subset).trans
        ((List.toFinset_card_le _).trans (by simpa using hlen))
    have hind (vA1 : PartyRun P false 1 hk1) :
        (if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then (μB p).toReal else 0) ≤
          (μB p).toReal * ∑ q ∈ roLogQueries p.2 \ roCacheDom E1,
            if q ∈ vA1.queries then (1 : ℝ) else 0 := by
      split_ifs with hex
      · rcases hex with ⟨q, hqp, hqA⟩
        exact le_mul_of_one_le_right ENNReal.toReal_nonneg <| by
          simpa [(mem_sdiff.mp hqA).1] using Finset.single_le_sum
            (f := fun q' => if q' ∈ vA1.queries then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (mem_sdiff.mpr ⟨hqp, (mem_sdiff.mp hqA).2⟩)
      · exact mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    calc _ ≤ ∑ vA1, w vA1 * ((μB p).toReal * ∑ q ∈ roLogQueries p.2 \ roCacheDom E1,
              if q ∈ vA1.queries then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun vA1 _ => mul_le_mul_of_nonneg_left (hind vA1) (hw_nonneg vA1)
      _ = (μB p).toReal * ∑ q ∈ roLogQueries p.2 \ roCacheDom E1,
            ∑ vA1, if q ∈ vA1.queries then w vA1 else 0 := by
          conv_lhs =>
            arg 2
            ext vA1
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ =>
            ((Finset.mul_sum _ _ _).trans
              (Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring)).symm
      _ ≤ (μB p).toReal * ∑ q ∈ roLogQueries p.2 \ roCacheDom E1,
            δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq =>
            (oneRound_alice_query_sum_le P hk1 m0 E1 q).trans
              (hnoHeavy q (mem_sdiff.mp hq).2)) ENNReal.toReal_nonneg
      _ ≤ (μB p).toReal *
            ((P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr hcard_p) (mul_nonneg hδ (Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => by
              dsimp only
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])))
            ENNReal.toReal_nonneg
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]

/-- Factor the one-round intersection fiber by Alice's turn-0 run `vA1` and Bob's run under `H`. -/
private theorem oneRound_real_inter_fiber_lhs (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (m0 : Msg) (E1 : ROCache Query Digest) :
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      open Classical in
      if roAgreesCache H E1 ∧ T ⟨0, by omega⟩ = m0 ∧
          HasIntersection vA.queries vB.queries (roCacheDom E1) then (μ x).toReal else 0) =
    ∑ vA1 : PartyRun P false 1 hk1, (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
      ∑ H : Query → Digest,
        open Classical in
        if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
          (PMF.uniformOfFintype (Query → Digest) H).toReal *
            (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
              decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := by
  classical
  intro hk1 μ progB
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) : (∑ T, ∑ vA, ∑ vB, if roAgreesCache H E1 ∧
          T ⟨0, by omega⟩ = m0 ∧ HasIntersection vA.queries vB.queries (roCacheDom E1) then
          (μ (H, T, vA, vB)).toReal else 0) =
      ∑ vA1 : PartyRun P false 1 hk1, (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
        if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
          (PMF.uniformOfFintype (Query → Digest) H).toReal *
            (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
              decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := by
    by_cases hHE : roAgreesCache H E1
    · simp only [hHE, true_and]
      have hstep1 : (∑ T, ∑ vA, ∑ vB, if T ⟨0, by omega⟩ = m0 ∧
            HasIntersection vA.queries vB.queries (roCacheDom E1) then
            (μ (H, T, vA, vB)).toReal else 0) =
          (PMF.uniformOfFintype (Query → Digest) H).toReal *
            ((execPrefix P P.rounds le_rfl H).toOuterMeasure
              {p : (Fin P.rounds → Msg) ×
                  PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl |
                let (T, vA, vB) := p
                T ⟨0, by omega⟩ = m0 ∧
                  HasIntersection vA.queries vB.queries (roCacheDom E1)}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by
            simp only [Set.mem_ofPred_eq, μ, fullPrefixLaw,
              Cslib.Probability.PMF.bind_map_prodMk_apply]
            ennreal_to_real
            split_ifs <;> ring
      rw [hstep1, oneRound_exec2_hit_eq P hR hsp0 hsp1 m0 E1 H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · simp [hHE]
  simp_rw [hH]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

/-- Swap Alice weight sum and `complete E1` expectation over Bob's execution log. -/
private theorem oneRound_real_inter_fiber_reord (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (E1 : ROCache Query Digest)
    (h1 : 1 < P.rounds) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, h1⟩ P.initB [m0]
    (∑ vA1 : PartyRun P false 1 hk1,
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H', T, vA, _) := x
        open Classical in
        if roAgreesCache H' E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0) *
      (((Cslib.RandomOracle.complete
          (Function.const Query (PMF.uniformOfFintype Digest)) E1).bind fun H =>
        (ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal) =
    ∑ H : Query → Digest, ((Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E1) H).toReal *
      ∑ vA1 : PartyRun P false 1 hk1,
        (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H', T, vA, _) := x
          open Classical in
          if roAgreesCache H' E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
            vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0) *
        ∑' p, open Classical in
          if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
            (ProbComp.eval (progB.runLog fun q => pure (H q)) p).toReal else 0 := by
  classical
  intro μ progB
  have hexp (H : Query → Digest) (S : Finset Query) :
      (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ S)) true).toReal =
      ∑' p : (Msg × P.StateB) × List (Query × Digest),
        if ∃ q ∈ roLogQueries p.2, q ∈ S then
          (ProbComp.eval (progB.runLog fun q => pure (H q)) p).toReal else 0 := by
    rw [PMF.map_apply,
      ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    exact tsum_congr fun p => by by_cases hp : ∃ q ∈ roLogQueries p.2, q ∈ S <;> simp [hp]
  have htoR (vA1 : PartyRun P false 1 hk1) :
      (∑ H, Cslib.RandomOracle.complete
          (Function.const Query (PMF.uniformOfFintype Digest)) E1 H *
        (ProbComp.eval (progB.runLog fun q => pure (H q))).map (fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal =
      ∑ H, ((Cslib.RandomOracle.complete
          (Function.const Query (PMF.uniformOfFintype Digest)) E1) H).toReal *
        (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal := by
    ennreal_to_real
  simp_rw [PMF.bind_apply, tsum_fintype, htoR, hexp]
  conv_lhs =>
    arg 2
    ext vA1
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vA1 _ => ?_
  rw [mul_left_comm]
  convert rfl

/-- Pointwise fixed-`H` fiber union bound over Bob's execution outcomes `p`. -/
private theorem oneRound_real_inter_inner_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (m0 : Msg) (E1 : ROCache Query Digest) (H : Query → Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E1,
      realPrefixQueryProb P 1 (by omega) E1 (fun _ => m0) q ≤
        δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0)) :
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (∑ vA1 : PartyRun P false 1 hk1,
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H', T, vA, _) := x
        open Classical in
        if roAgreesCache H' E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0) *
      ∑' p : (Msg × P.StateB) × List (Query × Digest),
        open Classical in
        if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
          (ProbComp.eval (progB.runLog fun q => pure (H q)) p).toReal else 0) ≤
      (P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) := by
  classical
  intro hk1 μ progB
  let μB := ProbComp.eval (progB.runLog fun q => pure (H q))
  have hbase : Summable fun p => (μB p).toReal :=
    ENNReal.summable_toReal (by rw [μB.tsum_coe]; exact ENNReal.one_ne_top)
  let f (vA1 : PartyRun P false 1 hk1) (p : (Msg × P.StateB) × List (Query × Digest)) : ℝ :=
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H', T, vA, _) := x
      if roAgreesCache H' E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
        vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0) *
      if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then (μB p).toReal else 0
  have hsumm (vA1 : PartyRun P false 1 hk1) : Summable (f vA1) :=
    Summable.mul_left _ (Summable.of_nonneg_of_le
      (fun _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hbase)
  have htsum1 : (∑' p, (μB p).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), μB.tsum_coe]
    simp
  simp_rw [← tsum_mul_left]
  calc _ = ∑' p : (Msg × P.StateB) × List (Query × Digest),
        ∑ vA1 : PartyRun P false 1 hk1, f vA1 p :=
        (Summable.tsum_finsetSum fun vA1 _ => hsumm vA1).symm
    _ ≤ ∑' p, (μB p).toReal *
          ((P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) :=
        Summable.tsum_le_tsum
          (fun p => by
            convert oneRound_log_union_bound P hk2 hsp1 δ hδ m0 E1 H hnoHeavy p
            dsimp only [μ]
            split_ifs <;> simp_all)
          (summable_sum fun vA1 _ => hsumm vA1) (hbase.mul_right _)
    _ = (P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) := by
        rw [tsum_mul_right, htsum1, one_mul]

/-- Per-`(m0, E1)` fiber bound for one-round (`rounds = 2`, Alice then Bob) real intersection. -/
private theorem oneRound_real_inter_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (m0 : Msg) (E1 : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E1,
      realPrefixQueryProb P 1 (by omega) E1 (fun _ => m0) q ≤
        δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0)) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      open Classical in
      if roAgreesCache H E1 ∧ T ⟨0, by omega⟩ = m0 ∧
          HasIntersection vA.queries vB.queries (roCacheDom E1) then
        (μ x).toReal else 0) ≤
      (P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0) := by
  classical
  intro μ
  have hk1 : 1 ≤ P.rounds := by omega
  have hk2 : 2 ≤ P.rounds := by omega
  have hcomplete1 : ∑ H : Query → Digest, ((Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E1) H).toReal = 1 := by
    have h := show (∑ H, Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E1 H) = 1 from by
      simpa [tsum_fintype] using (Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E1).tsum_coe
    ennreal_to_real at h
    exact h
  rw [oneRound_real_inter_fiber_lhs P hR hsp0 hsp1 m0 E1]
  dsimp only
  simp_rw [oneRound_hit_indep_of_vA1 P E1, ← mul_assoc,
    oneRound_alice_marginal_weight P hk1 hsp0 m0 E1]
  rw [oneRound_real_inter_fiber_reord P hk1 m0 E1 (by omega)]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
    (by convert oneRound_real_inter_inner_le P hk2 hsp1 δ hδ m0 E1 H hnoHeavy)
    ENNReal.toReal_nonneg).trans_eq ?_
  rw [← Finset.sum_mul, hcomplete1, one_mul]

/-! ### One-Round Key-Recovery Theorem and Markov-Truncated Attack -/

/-- **One-Round Real-Intersection Bound**: for any 1-round (2-turn: Alice then Bob) protocol `P`,
`Pr_real[HasIntersection Q_A Q_B (roCacheDom (heavyQueryEve P δ H T))] ≤ P.partyBudget true * δ`. -/
theorem heavyQueryEve_oneRound_real_intersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ x).toReal *
        (if HasIntersection vA.queries vB.queries
            (roCacheDom (heavyQueryEve P δ H T)) then 1 else 0)) ≤
      (P.partyBudget true : ℝ) * δ := by
  classical
  have hk1 : 1 ≤ P.rounds := by omega
  have hmono : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, vA, vB) := x
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          (if HasIntersection vA.queries vB.queries
              (roCacheDom (heavyQueryEve P δ H T)) then 1 else 0)) ≤
      ∑ x, let (H, T, vA, vB) := x
        (fullPrefixLaw P P.rounds le_rfl x).toReal *
          (if HasIntersection vA.queries vB.queries
              (roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T 1 hk1)) then 1 else 0) := by
    have hdom (H : Query → Digest) (T : Fin P.rounds → Msg) :
        roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T 1 hk1) ⊆
          roCacheDom (heavyQueryEve P δ H T) := by
      have hgen (n : ℕ) (hn : n ≤ P.rounds) (h2 : n = 2) :
          roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T 1 hk1) ⊆
            roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T n hn) := by
        subst h2
        exact evePhaseLoop_dom_subset _ H (Fintype.card Query) _
      exact hgen P.rounds le_rfl hR
    refine Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ =>
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2.1,
        fun hm => h1.choose_spec.2.2 (hdom H T hm)⟩ h2
    · norm_num
    · exact le_rfl
  refine hmono.trans (evePrefix_expectation_le_of_fiber P (heavyQueryPick P δ) 1 hk1
    (fun _ _ E vA vB => if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0)
    ((P.partyBudget true : ℝ) * δ) ?_)
  rintro T_1 E1 ⟨T, hT, hv⟩
  have hT1eq : T_1 = fun _ => T_1 0 := funext fun ⟨0, _⟩ => rfl
  have hfib : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T', vA, vB) := x
        if roAgreesCache H E1 ∧ truncateTranscript hk1 T' = T_1 then
          (fullPrefixLaw P P.rounds le_rfl x).toReal *
            (if HasIntersection vA.queries vB.queries (roCacheDom E1) then 1 else 0) else 0) =
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T', vA, vB) := x
        if roAgreesCache H E1 ∧ T' ⟨0, by omega⟩ = T_1 0 ∧
            HasIntersection vA.queries vB.queries (roCacheDom E1) then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
    refine Finset.sum_congr rfl fun ⟨H, T', vA, vB⟩ _ => ?_
    have htr : truncateTranscript hk1 T' = T_1 ↔ T' ⟨0, by omega⟩ = T_1 0 :=
      ⟨fun h => by simpa [truncateTranscript] using congrFun h 0,
        fun h => funext fun ⟨0, _⟩ => h⟩
    dsimp only
    by_cases h1 : roAgreesCache H E1 <;> by_cases h2 : T' ⟨0, by omega⟩ = T_1 0 <;>
      by_cases h3 : HasIntersection vA.queries vB.queries (roCacheDom E1) <;> simp [htr, h1, h2, h3]
  rw [(Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by dsimp only).trans hfib,
    show realPrefixCacheProb P 1 hk1 E1 T_1 =
      realPrefixCacheProb P 1 hk1 E1 (fun _ => T_1 0) from congrArg _ hT1eq]
  refine oneRound_real_inter_fiber_le P hR hsp0 hsp1 δ hδ (T_1 0) E1 fun q hq => ?_
  have hno := heavyQueryPick_valid_no_heavy P ⟨0, hk1⟩ δ T E1 hv q hq
  rw [show truncateTranscript hk1 T = fun _ => T_1 0 from hT.trans hT1eq] at hno
  exact hno.le

/-- **One-Round Key-Recovery Theorem for `heavyQueryEve δ`** (Layer 2 specialization toward
`[ImpagliazzoRudich1989]` / `[BarakMahmoody2009]`, `#13735`): for any 1-round (2-turn) protocol `P`
and `δ ≥ 0`, sampling `k_E` from Alice's independent posterior yields
`Pr[k_E = k_B] ≥ P.agreementProb - P.totalBudget * δ`. -/
theorem heavyQueryEve_oneRound_success_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        alicePosteriorKeyProb P (heavyQueryEve P δ H T) T
          (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - (P.totalBudget : ℝ) * δ := by
  classical
  intro μ prEve
  have hrec := eve_key_recovery_ge P (heavyQueryEve P δ)
    (eveMultiRoundValid P (heavyQueryPick P δ))
    (fun H T E => eveMultiRoundCache_eq_iff P (heavyQueryPick P δ) H T E)
  have hreal := heavyQueryEve_oneRound_real_intersection_le P hR hsp0 hsp1 δ hδ
  have hindep := heavyQueryEve_indep_intersection_le P (by omega) δ hδ
  dsimp only [prEve] at *
  have hbud : (P.partyBudget false : ℝ) * δ + (P.partyBudget true : ℝ) * δ =
      (P.totalBudget : ℝ) * δ := by
    rw [← add_mul, show (P.partyBudget false : ℝ) + (P.partyBudget true : ℝ) =
      (P.totalBudget : ℝ) from by exact_mod_cast P.partyBudget_add]
  linarith

/-- **Markov-Truncated One-Round Attack** (Layer 2 specialization toward `[ImpagliazzoRudich1989]` /
`[BarakMahmoody2009]`, `#13735`): truncating `heavyQueryEve` at `Q_max = ⌈4 * q ^ 2 / ε ^ 2⌉`
queries yields a strict `ProbOracleComp.IsQueryBounded` eavesdropper achieving
`Pr[k_E = k_B] ≥ P.agreementProb - ε`. -/
theorem heavyQueryEve_oneRound_truncated_attack (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (ε : ℝ) (hε : 0 < ε) (hq : 0 < P.totalBudget) :
    let δ := ε / (2 * (P.totalBudget : ℝ))
    let Q_max := Nat.ceil (4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2)
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        (((ProbComp.eval ((eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max).runLog
          fun q => pure (H q))).map Prod.fst) (heavyQueryEve P δ H T)).toReal *
          alicePosteriorKeyProb P (heavyQueryEve P δ H T) T
            (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ P.agreementProb - ε := by
  classical
  intro δ Q_max μ prTruncEve
  refine ⟨fun T => eveTruncatedOracleComp_isQueryBounded P _ T Q_max, ?_⟩
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hQ_ge : 4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 ≤ (Q_max : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q_max := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hQ_ge)
  have hsucc := heavyQueryEve_oneRound_success_ge P hR hsp0 hsp1 δ hδ.le
  have htail := heavyQueryEve_markov_tail P δ hδ Q_max hQ_pos
  have htail_le : (P.totalBudget : ℝ) / (δ * (Q_max : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hδ (Nat.cast_pos.mpr hQ_pos))]
    have h1 : (P.totalBudget : ℝ) / (ε / 2) = 4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 * δ := by
      simp only [δ]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right hQ_ge hδ.le
    have h3 : (P.totalBudget : ℝ) ≤ (ε / 2) * ((Q_max : ℝ) * δ) := by
      rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ε / 2)]; linarith
    linarith
  have hdiff := truncated_eve_recovery_loss_le P (heavyQueryEve P δ)
    (fun T => eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max) Q_max
    (fun H T hfit => eveTruncatedOracleComp_eq_of_card_le P (heavyQueryPick P δ) H T Q_max hfit)
  dsimp only [prTruncEve] at *
  have hqd : (P.totalBudget : ℝ) * δ = ε / 2 := by simp only [δ]; field_simp
  linarith

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
