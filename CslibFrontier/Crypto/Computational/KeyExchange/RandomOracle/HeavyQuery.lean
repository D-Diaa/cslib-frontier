/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.AdaptiveEve

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heavy-Query Eavesdropper (`heavyQueryEve`)

This module defines the unconditioned Layer 2 heavy-query eavesdropper `heavyQueryEve P δ`
stepping toward the Impagliazzo–Rudich / Barak–Mahmoody random-oracle key-exchange separation
attacks tracked at https://github.com/cslib-community/cslib-frontier/issues/13735. Citations to
`[ImpagliazzoRudich1989]` and `[BarakMahmoody2009]` are from bibliographic metadata only
(`references.bib`). It proves expected-query bounds (`≤ totalBudget / δ`, hence
`≤ 2 * totalBudget ^ 2 / ε` for `δ = ε / (2 * totalBudget)`), Markov tail and truncation-loss
bounds, and the unconditional independent-intersection bound (`≤ P.partyBudget false * δ`)
across arbitrary rounds.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryPick`: greedy query selector
  picking an uncached `δ`-heavy query relative to the current transcript prefix.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve`: cache produced by running
  `heavyQueryPick` across all protocol rounds.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_expected_queries_le`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_expected_queries_quad`:
  expected-query upper bounds for `heavyQueryEve`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.markov_tail_of_expected_le`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_markov_tail`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.alicePosteriorKeyProb_bounds`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.truncated_eve_recovery_loss_le`:
  Markov tail bound, posterior bounds, and truncation loss for budget-capped execution.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryPick_valid_no_heavy`:
  round-halting guarantee that no uncached query remains `δ`-heavy after a valid phase.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_indep_intersection_le`:
  unconditional independent-intersection bound `≤ P.partyBudget false * δ` across arbitrary rounds.

## References

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Unconditioned Heavy-Query Eavesdropper (`heavyQueryEve`) -/

/-- Query picker for `heavyQueryEve δ`: selects an uncached query `q` with
`Pr_real[q ∈ Q_A ∪ Q_B | T_{≤ r+1}, E] ≥ δ` if one exists. -/
@[expose] noncomputable def heavyQueryPick (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (r : Fin P.rounds) (T_r : Fin (r.val + 1) → Msg) (E : ROCache Query Digest) :
    Option Query :=
  open Classical in
  if h : ∃ q : Query, E q = none ∧
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E T_r ≤
        realPrefixQueryProb P (r.val + 1) r.isLt E T_r q then
    some (Classical.choose h)
  else none

/-- Cache produced by `heavyQueryEve δ` after running all rounds of protocol `P`. -/
@[expose] noncomputable def heavyQueryEve (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (H : Query → Digest) (T : Fin P.rounds → Msg) : ROCache Query Digest :=
  eveMultiRoundCache P (heavyQueryPick P δ) H T

/-- **Expected Query Bound for `heavyQueryEve δ`**: across arbitrary rounds,
`E[|E_final|] ≤ P.totalBudget / δ`. -/
theorem heavyQueryEve_expected_queries_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom (heavyQueryEve P δ H T)).card : ℝ)) ≤
      (P.totalBudget : ℝ) / δ := by
  apply adaptiveEve_expected_queries_le P (heavyQueryPick P δ) δ hδ
  intro r T_r E q hpick _
  unfold heavyQueryPick at hpick
  split_ifs at hpick with hex
  injection hpick with hq; rw [← hq]; exact (Classical.choose_spec hex).2

/-- Quadratic expected-query bound for `δ = ε / (2 * q)`: `E[|E_final|] ≤ 2 * q ^ 2 / ε`. -/
theorem heavyQueryEve_expected_queries_quad (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (ε : ℝ) (hε : 0 < ε) (hq : 0 < P.totalBudget) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let δ := ε / (2 * (P.totalBudget : ℝ))
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      (μ x).toReal * ((roCacheDom (heavyQueryEve P δ H T)).card : ℝ)) ≤
      2 * (P.totalBudget : ℝ) ^ 2 / ε := by
  intro μ δ
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine (heavyQueryEve_expected_queries_le P δ hδ).trans_eq ?_
  simp only [δ]; field_simp

/-- Finite `ℕ` Markov tail bound via `Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum`:
if `E[f] ≤ B`, then `Pr[Q_max < f] ≤ B / Q_max`. -/
theorem markov_tail_of_expected_le {α : Type} [Fintype α]
    (μ : PMF α) (f : α → ℕ) (B : ℝ) (hE : (∑ x, (μ x).toReal * (f x : ℝ)) ≤ B)
    (Q_max : ℕ) (hQ : 0 < Q_max) :
    (μ.toOuterMeasure {x | Q_max < f x}).toReal ≤ B / (Q_max : ℝ) := by
  have hQR : (0 : ℝ) < Q_max := Nat.cast_pos.mpr hQ
  have hmarkov : (Q_max : ℝ≥0∞) * μ.toOuterMeasure {x | Q_max < f x} ≤
      ∑ x, μ x * (f x : ℝ≥0∞) := by
    calc (Q_max : ℝ≥0∞) * μ.toOuterMeasure {x | Q_max < f x}
        ≤ (Q_max : ℝ≥0∞) * μ.toOuterMeasure {x | (Q_max : ℝ≥0∞) ≤ (f x : ℝ≥0∞)} :=
          mul_le_mul_of_nonneg_left
            (μ.toOuterMeasure.mono fun _ hx =>
              show (Q_max : ℝ≥0∞) ≤ (f _ : ℝ≥0∞) from Nat.cast_le.mpr (Nat.le_of_lt hx)) zero_le
      _ ≤ ∑' x, μ x * (f x : ℝ≥0∞) :=
          Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum μ (fun x => (f x : ℝ≥0∞)) Q_max
      _ = ∑ x, μ x * (f x : ℝ≥0∞) := tsum_fintype _
  have hne : ∑ x, μ x * (f x : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun x _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.natCast_ne_top _)
  ennreal_to_real at hmarkov
  rw [le_div_iff₀ hQR, mul_comm]
  exact hmarkov.trans hE

/-- Markov tail bound: probability that `heavyQueryEve δ` exceeds `Q_max` queries is at most
`P.totalBudget / (δ * Q_max)`. -/
theorem heavyQueryEve_markov_tail (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 < δ) (Q_max : ℕ) (hQ : 0 < Q_max) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (μ.toOuterMeasure
      {x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl |
        let (H, T, _, _) := x
        Q_max < (roCacheDom (heavyQueryEve P δ H T)).card}).toReal ≤
      (P.totalBudget : ℝ) / (δ * (Q_max : ℝ)) := by
  intro μ
  refine (markov_tail_of_expected_le μ
    (fun x => let (H, T, _, _) := x; (roCacheDom (heavyQueryEve P δ H T)).card)
    ((P.totalBudget : ℝ) / δ) (heavyQueryEve_expected_queries_le P δ hδ) Q_max hQ).trans_eq ?_
  rw [div_div]

/-- Posterior key probability always lies in `[0, 1]`. -/
theorem alicePosteriorKeyProb_bounds (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [DecidableEq Key]
    (E : ROCache Query Digest) (T : Fin P.rounds → Msg) (k : Key) :
    0 ≤ alicePosteriorKeyProb P E T k ∧ alicePosteriorKeyProb P E T k ≤ 1 := by
  unfold alicePosteriorKeyProb aliceIndepTotal
  dsimp only
  have hnn : ∀ vA : PartyRun P false P.rounds le_rfl,
      0 ≤ partyIndepWeight P false P.rounds le_rfl E T vA := fun _ =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have haPos : 0 < ∑ vA, partyIndepWeight P false P.rounds le_rfl E T vA :=
      lt_of_le_of_ne (Finset.sum_nonneg fun vA _ => hnn vA) (Ne.symm h0)
    refine ⟨div_nonneg (Finset.sum_nonneg fun vA _ => by
      split_ifs <;> [exact hnn vA; exact le_rfl]) haPos.le, ?_⟩
    rw [div_le_one haPos]
    exact Finset.sum_le_sum fun vA _ => by split_ifs <;> [exact le_rfl; exact hnn vA]

/-- Generic truncation-loss lemma: if an oracle computation `truncComp` reproduces `eveCache H T`
whenever `|roCacheDom (eveCache H T)| ≤ Q_max`, then truncating loses at most the Markov
tail. -/
theorem truncated_eve_recovery_loss_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (eveCache : (Query → Digest) → (Fin P.rounds → Msg) → ROCache Query Digest)
    (truncComp : (Fin P.rounds → Msg) → ProbOracleComp (ROSpec Query Digest) (ROCache Query Digest))
    (Q_max : ℕ)
    (hmatch : ∀ H T, (roCacheDom (eveCache H T)).card ≤ Q_max →
      (ProbComp.eval ((truncComp T).runLog fun q => pure (H q))).map Prod.fst =
        PMF.pure (eveCache H T)) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, vB) := x
        (μ x).toReal *
          alicePosteriorKeyProb P (eveCache H T) T (P.bobKey vB.lastState (List.ofFn T))) -
      (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, vB) := x
        (μ x).toReal *
          (((ProbComp.eval ((truncComp T).runLog fun q => pure (H q))).map Prod.fst)
            (eveCache H T)).toReal *
          alicePosteriorKeyProb P (eveCache H T) T (P.bobKey vB.lastState (List.ofFn T))) ≤
      (μ.toOuterMeasure
        {x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl |
          let (H, T, _, _) := x
          Q_max < (roCacheDom (eveCache H T)).card}).toReal := by
  classical
  intro μ
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  simp only [Set.mem_ofPred_eq]
  by_cases hfit : (roCacheDom (eveCache H T)).card ≤ Q_max
  · have hnot : ¬ Q_max < (roCacheDom (eveCache H T)).card := by omega
    simp only [hnot, ↓reduceIte, hmatch H T hfit, PMF.pure_apply_self, ENNReal.toReal_one,
      mul_one, sub_self, le_rfl]
  · have hlt : Q_max < (roCacheDom (eveCache H T)).card := by omega
    have ⟨hpost_nn, hpost_le1⟩ := alicePosteriorKeyProb_bounds P (eveCache H T) T
      (P.bobKey vB.lastState (List.ofFn T))
    simp only [hlt, ↓reduceIte]
    have hnn : 0 ≤ (μ (H, T, vA, vB)).toReal *
        (((ProbComp.eval ((truncComp T).runLog fun q => pure (H q))).map Prod.fst)
          (eveCache H T)).toReal *
        alicePosteriorKeyProb P (eveCache H T) T (P.bobKey vB.lastState (List.ofFn T)) :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hpost_nn
    have hle := mul_le_of_le_one_right (a := (μ (H, T, vA, vB)).toReal)
      ENNReal.toReal_nonneg hpost_le1
    linarith

/-! ### Unconditional Independent-Intersection Bound Across Arbitrary Rounds -/

/-- After phase `r` of `heavyQueryPick P δ` reaches a valid cache `E`, no uncached query remains
`δ`-heavy on the `(T_{≤ r+1}, E)` fiber. -/
theorem heavyQueryPick_valid_no_heavy (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (r : Fin P.rounds) (δ : ℝ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hv : evePrefixValid P (heavyQueryPick P δ) T (r.val + 1) r.isLt E)
    (q : Query) (hq : q ∉ roCacheDom E) :
    realPrefixQueryProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) q <
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) := by
  classical
  let H0 : Query → Digest := fun x => (E x).getD (Classical.choice inferInstance)
  have hEq : evePrefixCache P (heavyQueryPick P δ) H0 T (r.val + 1) r.isLt = E :=
    (evePrefixCache_eq_iff P (heavyQueryPick P δ) H0 T (r.val + 1) r.isLt E).mpr
      ⟨hv, fun x d hx => by simp [H0, hx]⟩
  have hhalted := evePhaseLoop_halted (heavyQueryPick P δ r (truncateTranscript r.isLt T)) H0
    (Fintype.card Query) (evePrefixCache P (heavyQueryPick P δ) H0 T r.val (Nat.le_of_lt r.isLt))
    (Nat.sub_le _ _)
  have hstep : evePhaseLoop (heavyQueryPick P δ r (truncateTranscript r.isLt T)) H0
      (Fintype.card Query)
      (evePrefixCache P (heavyQueryPick P δ) H0 T r.val (Nat.le_of_lt r.isLt)) = E := hEq
  rw [hstep] at hhalted
  have hnone : E q = none := by simpa [roCacheDom, Option.isSome_iff_ne_none] using hq
  by_contra hge; push Not at hge
  have hex : ∃ q', E q' = none ∧
      δ * realPrefixCacheProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) ≤
        realPrefixQueryProb P (r.val + 1) r.isLt E (truncateTranscript r.isLt T) q' :=
    ⟨q, hnone, hge⟩
  have hpick : heavyQueryPick P δ r (truncateTranscript r.isLt T) E =
      some (Classical.choose hex) := by unfold heavyQueryPick; simp [hex]
  exact hhalted _ hpick (Classical.choose_spec hex).1

/-- Relating Bob's query-hit sum on fiber `(T, E)` to `realPrefixQueryProb`. -/
private theorem bob_query_sum_le_realPrefixQueryProb (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (T : Fin P.rounds → Msg) (E : ROCache Query Digest) (q : Query) :
    (∑ vB : PartyRun P true P.rounds le_rfl, if q ∈ vB.queries then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
      realPrefixQueryProb P P.rounds le_rfl E T q := by
  classical
  have hrel : ∀ (vA : PartyRun P false P.rounds le_rfl) (vB : PartyRun P true P.rounds le_rfl),
      realRunWithCacheProb P P.rounds le_rfl E T vA vB =
        ∑ H, if roAgreesCache H E then (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal
          else 0 := fun vA vB => by
    unfold realRunWithCacheProb
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_eq_single (T, vA, vB)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrel]
  unfold realPrefixQueryProb
  simp only [Fintype.sum_prod_type]
  have hL : (∑ vB : PartyRun P true P.rounds le_rfl, if q ∈ vB.queries then
        ∑ vA : PartyRun P false P.rounds le_rfl,
          ∑ H, if roAgreesCache H E then (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal
            else 0 else 0) =
      ∑ H : Query → Digest, ∑ vA : PartyRun P false P.rounds le_rfl,
        ∑ vB : PartyRun P true P.rounds le_rfl,
          if roAgreesCache H E ∧ q ∈ vB.queries then
            (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 := by
    have hpush : (∑ vB : PartyRun P true P.rounds le_rfl, if q ∈ vB.queries then
          ∑ vA : PartyRun P false P.rounds le_rfl, ∑ H, if roAgreesCache H E then
            (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 else 0) =
        ∑ vB, ∑ vA, ∑ H, if roAgreesCache H E ∧ q ∈ vB.queries then
          (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 :=
      Finset.sum_congr rfl fun vB _ => by
        by_cases hqB : q ∈ vB.queries
        · simp only [hqB, ↓reduceIte, and_true]
        · simp only [hqB, ↓reduceIte, and_false]; exact (Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => rfl).symm
    rw [hpush]
    calc (∑ vB : PartyRun P true P.rounds le_rfl,
            ∑ vA : PartyRun P false P.rounds le_rfl, ∑ H : Query → Digest,
              if roAgreesCache H E ∧ q ∈ vB.queries then
                (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0)
        = ∑ vB : PartyRun P true P.rounds le_rfl, ∑ H : Query → Digest,
            ∑ vA : PartyRun P false P.rounds le_rfl,
              if roAgreesCache H E ∧ q ∈ vB.queries then
                (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ H : Query → Digest, ∑ vB : PartyRun P true P.rounds le_rfl,
            ∑ vA : PartyRun P false P.rounds le_rfl,
              if roAgreesCache H E ∧ q ∈ vB.queries then
                (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 :=
          Finset.sum_comm
      _ = ∑ H : Query → Digest, ∑ vA : PartyRun P false P.rounds le_rfl,
            ∑ vB : PartyRun P true P.rounds le_rfl,
              if roAgreesCache H E ∧ q ∈ vB.queries then
                (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0 := by
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hL]
  refine Finset.sum_le_sum fun H _ => ?_
  calc (∑ vA : PartyRun P false P.rounds le_rfl,
          ∑ vB : PartyRun P true P.rounds le_rfl,
            if roAgreesCache H E ∧ q ∈ vB.queries then
              (fullPrefixLaw P P.rounds le_rfl (H, T, vA, vB)).toReal else 0)
      ≤ ∑ vA : PartyRun P false P.rounds le_rfl,
          ∑ vB : PartyRun P true P.rounds le_rfl, ∑ T' : Fin P.rounds → Msg,
            if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T ∧
                q ∈ vA.queries ∪ vB.queries then
              (fullPrefixLaw P P.rounds le_rfl (H, T', vA, vB)).toReal else 0 := by
        refine Finset.sum_le_sum fun vA _ => Finset.sum_le_sum fun vB _ => ?_
        have hsing := Finset.single_le_sum (f := fun T' : Fin P.rounds → Msg =>
          if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T ∧ q ∈ vA.queries ∪ vB.queries then
            (fullPrefixLaw P P.rounds le_rfl (H, T', vA, vB)).toReal else 0)
          (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ T)
        refine le_trans ?_ hsing
        have htrT : truncateTranscript le_rfl T = T := funext fun _ => rfl
        by_cases h : roAgreesCache H E ∧ q ∈ vB.queries
        · simp [h.1, h.2, htrT]
        · simp only [h, ↓reduceIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    _ = ∑ vA : PartyRun P false P.rounds le_rfl, ∑ T' : Fin P.rounds → Msg,
          ∑ vB : PartyRun P true P.rounds le_rfl,
            if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T ∧
                q ∈ vA.queries ∪ vB.queries then
              (fullPrefixLaw P P.rounds le_rfl (H, T', vA, vB)).toReal else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ T' : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
          ∑ vB : PartyRun P true P.rounds le_rfl,
            if roAgreesCache H E ∧ truncateTranscript le_rfl T' = T ∧
                q ∈ vA.queries ∪ vB.queries then
              (fullPrefixLaw P P.rounds le_rfl (H, T', vA, vB)).toReal else 0 := Finset.sum_comm

/-- Per-`(vA')` union bound inside `heavyQueryEve_indep_fiber_le`. -/
private theorem heavyQueryEve_indep_inner_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      realPrefixQueryProb P P.rounds le_rfl E T q ≤
        δ * realPrefixCacheProb P P.rounds le_rfl E T)
    (vA' : PartyRun P false P.rounds le_rfl) :
    (∑ vB, if HasIntersection vA'.queries vB.queries (roCacheDom E) then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
      (P.partyBudget false : ℝ) * δ * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  let Z := realPrefixCacheProb P P.rounds le_rfl E T
  have hZ_nn : 0 ≤ Z :=
    Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => by
      dsimp only; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hunion (vB : PartyRun P true P.rounds le_rfl) :
      (if HasIntersection vA'.queries vB.queries (roCacheDom E) then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) ≤
      ∑ q ∈ vA'.queries \ roCacheDom E, if q ∈ vB.queries then
        ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 := by
    by_cases hi : HasIntersection vA'.queries vB.queries (roCacheDom E)
    · rcases hi with ⟨q, hqA, hqB, hqE⟩
      have hi' : HasIntersection vA'.queries vB.queries (roCacheDom E) := ⟨q, hqA, hqB, hqE⟩
      simp only [hi', ↓reduceIte]
      conv_lhs =>
        rw [← show (if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0) =
          ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB from by simp [hqB]]
      exact Finset.single_le_sum (f := fun q => if q ∈ vB.queries then
          ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0)
        (fun _ _ => by split_ifs <;> [exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg;
          exact le_rfl])
        (mem_sdiff.mpr ⟨hqA, hqE⟩)
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by
        split_ifs <;> [exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg; exact le_rfl]
  calc _ ≤ ∑ vB, ∑ q ∈ vA'.queries \ roCacheDom E, if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 :=
          Finset.sum_le_sum fun vB _ => hunion vB
    _ = ∑ q ∈ vA'.queries \ roCacheDom E, ∑ vB, if q ∈ vB.queries then
            ∑ vA, realRunWithCacheProb P P.rounds le_rfl E T vA vB else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ vA'.queries \ roCacheDom E, δ * Z := Finset.sum_le_sum fun q hq =>
          (bob_query_sum_le_realPrefixQueryProb P T E q).trans (hnoHeavy q (mem_sdiff.mp hq).2)
    _ = ((vA'.queries \ roCacheDom E).card : ℝ) * (δ * Z) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (P.partyBudget false : ℝ) * δ * Z := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδ hZ_nn)
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans vA'.card_queries_le

/-- Per-fiber independent-intersection bound for `heavyQueryEve P δ`. -/
private theorem heavyQueryEve_indep_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (E : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E,
      realPrefixQueryProb P P.rounds le_rfl E T q ≤
        δ * realPrefixCacheProb P P.rounds le_rfl E T) :
    (∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T vA vB *
      indepIntersectionCondProb P E T vB) ≤
      (P.partyBudget false : ℝ) * δ * realPrefixCacheProb P P.rounds le_rfl E T := by
  classical
  let w := fun vA => partyIndepWeight P false P.rounds le_rfl E T vA
  let p := fun vA vB => realRunWithCacheProb P P.rounds le_rfl E T vA vB
  let Z := realPrefixCacheProb P P.rounds le_rfl E T
  have hw_nn : ∀ vA, 0 ≤ w vA := fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hZ_nn : 0 ≤ Z :=
    Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => by
      dsimp only; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  by_cases ha0 : ∑ vA, w vA = 0
  · have hz : (∑ vA, ∑ vB, p vA vB * indepIntersectionCondProb P E T vB) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [indepIntersectionCondProb, aliceIndepTotal, w, ha0]
    rw [hz]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) hZ_nn
  · have haPos : 0 < ∑ vA, w vA :=
      lt_of_le_of_ne (Finset.sum_nonneg fun vA _ => hw_nn vA) (Ne.symm ha0)
    have hrew : (∑ vA, ∑ vB, p vA vB * indepIntersectionCondProb P E T vB) =
        ∑ vA', (w vA' / ∑ vA, w vA) *
          (∑ vB, if HasIntersection vA'.queries vB.queries (roCacheDom E) then
            ∑ vA, p vA vB else 0) := by
      have h1 : (∑ vA, ∑ vB, p vA vB * indepIntersectionCondProb P E T vB) =
          ∑ vA', ∑ vB, if HasIntersection vA'.queries vB.queries (roCacheDom E) then
            (w vA' / ∑ vA, w vA) * ∑ vA, p vA vB else 0 := by
        rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun vB _ => ?_
        simp only [indepIntersectionCondProb, aliceIndepTotal, w, ha0, ↓reduceIte]
        rw [← Finset.sum_mul, mul_comm, Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [h1]; refine Finset.sum_congr rfl fun vA' _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hrew]
    calc _ ≤ ∑ vA', (w vA' / ∑ vA, w vA) * ((P.partyBudget false : ℝ) * δ * Z) :=
          Finset.sum_le_sum fun vA' _ => mul_le_mul_of_nonneg_left
            (heavyQueryEve_indep_inner_le P δ hδ T E hnoHeavy vA')
            (div_nonneg (hw_nn vA') haPos.le)
      _ = ((∑ vA', w vA') / ∑ vA, w vA) * ((P.partyBudget false : ℝ) * δ * Z) := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ = (P.partyBudget false : ℝ) * δ * Z := by rw [div_self ha0, one_mul]

/-- **Unconditional Independent-Intersection Bound for `heavyQueryEve δ`**: for every protocol `P`
with `P.rounds > 0` and `δ ≥ 0`,
`Pr_indep[HasIntersection Q_A' Q_B (roCacheDom (heavyQueryEve P δ H T))]`
is at most `P.partyBudget false * δ`. -/
theorem heavyQueryEve_indep_intersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hR : 0 < P.rounds) (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal * indepIntersectionCondProb P (heavyQueryEve P δ H T) T vB) ≤
      (P.partyBudget false : ℝ) * δ := by
  classical
  refine evePrefix_expectation_le_of_fiber P (heavyQueryPick P δ) P.rounds le_rfl
    (fun _ T E _ vB => indepIntersectionCondProb P E T vB) ((P.partyBudget false : ℝ) * δ) ?_
  rintro T E ⟨T', hT', hv⟩
  have hTT : T' = T := funext fun i => congrFun hT' i
  subst hTT
  have htr : ∀ T1, truncateTranscript le_rfl T1 = T' ↔ T1 = T' := fun _ =>
    ⟨fun h => funext fun i => congrFun h i, fun h => h ▸ rfl⟩
  have hfib : (∑ x, let (H, T1, vA, vB) := x
      if roAgreesCache H E ∧ truncateTranscript le_rfl T1 = T' then
        (fullPrefixLaw P P.rounds le_rfl x).toReal * indepIntersectionCondProb P E T1 vB else 0) =
      ∑ vA, ∑ vB, realRunWithCacheProb P P.rounds le_rfl E T' vA vB *
        indepIntersectionCondProb P E T' vB := by
    simp only [Fintype.sum_prod_type]
    have h1 : (∑ H, ∑ T1, ∑ vA, ∑ vB, if roAgreesCache H E ∧ truncateTranscript le_rfl T1 = T' then
          (fullPrefixLaw P P.rounds le_rfl (H, T1, vA, vB)).toReal *
            indepIntersectionCondProb P E T1 vB else 0) =
        ∑ H, ∑ vA, ∑ vB, if roAgreesCache H E then
          (fullPrefixLaw P P.rounds le_rfl (H, T', vA, vB)).toReal *
            indepIntersectionCondProb P E T' vB else 0 :=
      Finset.sum_congr rfl fun H _ => by
        rw [Finset.sum_eq_single T']
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [htr]
        · intro T1 _ hne; exact Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [htr, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun vA _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun vB _ => ?_
    unfold realRunWithCacheProb
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_eq_single (T', vA, vB)]
    · by_cases hE : roAgreesCache H E <;> simp [hE]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [(Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by dsimp only; congr 1).trans hfib]
  refine heavyQueryEve_indep_fiber_le P δ hδ T' E fun q hq => ?_
  let rLast : Fin P.rounds := ⟨P.rounds - 1, by omega⟩
  have hcast : ∀ k (hk : k = P.rounds) (hk' : k ≤ P.rounds),
      evePrefixValid P (heavyQueryPick P δ) T' k hk' E ↔
        evePrefixValid P (heavyQueryPick P δ) T' P.rounds le_rfl E := fun k hk _ => by
    subst hk; rfl
  have hvLast : evePrefixValid P (heavyQueryPick P δ) T' (rLast.val + 1) rLast.isLt E :=
    (hcast (rLast.val + 1) (by dsimp [rLast]; omega) rLast.isLt).mpr hv
  have hno := heavyQueryPick_valid_no_heavy P rLast δ T' E hvLast q hq
  have hlast_tr : ∀ T1 : Fin P.rounds → Msg,
      truncateTranscript rLast.isLt T1 = truncateTranscript rLast.isLt T' ↔ T1 = T' := fun T1 =>
    ⟨fun h => funext fun i => by
      simpa [truncateTranscript] using congrFun h ⟨i.val, by simp [rLast]; omega⟩, fun h => h ▸ rfl⟩
  have hC : realPrefixCacheProb P (rLast.val + 1) rLast.isLt E (truncateTranscript rLast.isLt T') =
      realPrefixCacheProb P P.rounds le_rfl E T' :=
    Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by dsimp only; simp [hlast_tr, htr]
  have hQ :
      realPrefixQueryProb P (rLast.val + 1) rLast.isLt E (truncateTranscript rLast.isLt T') q =
      realPrefixQueryProb P P.rounds le_rfl E T' q :=
    Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by dsimp only; simp [hlast_tr, htr]
  rw [hC, hQ] at hno; exact hno.le

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
