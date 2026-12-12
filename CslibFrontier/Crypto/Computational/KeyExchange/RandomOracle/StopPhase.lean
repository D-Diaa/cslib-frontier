/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.AdaptiveEve

/-!
# Single-Phase Stopping-Time Adaptive Query Loop

This module defines the stop-on-predicate adaptive query loop `eveStopPhaseLoop` and its
reachability predicate `eveStopPhaseValid` as unregistered intermediate steps toward the
multi-round random-oracle attack roadmap tracked at
https://github.com/cslib-community/cslib-frontier/issues/13735.

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseLoop`: single-phase adaptive
  query loop running `pick` until `stop E` holds or fuel runs out, defined directly via the guarded
  picker specialization of `evePhaseLoop`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseValid`: oracle-independent
  reachability predicate characterizing outputs of `eveStopPhaseLoop`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseLoop_stopping_and_le_of_ext`:
  if every extension `E` of `E0` satisfying `stop E` has conditional probability of `Bad` at least
  `lam`, then `lam * Pr[stopped] ≤ Pr[Bad ∧ stopped]`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseValid_extends`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseLoop_extends`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseLoop_eq_iff`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseLoop_halted`,
  `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.eveStopPhaseLoop_fst_eq_evePhaseLoop`:
  extension, exact validity/oracle-agreement characterization, halting, and `evePhaseLoop` bridge.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Finset
open scoped BigOperators

variable {Query Digest Msg Key : Type}

/-! ### Stopping-Time Adaptive Phase Loop -/

/-- Run `pick` for at most `fuel` steps, stopping early if `stop E` holds. -/
@[expose] def eveStopPhaseLoop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest)
    (fuel : ℕ) (E0 : ROCache Query Digest) : ROCache Query Digest × Bool :=
  let E := evePhaseLoop (fun E => if stop E then none else pick E) H fuel E0
  (E, stop E)

/-- Reachability predicate for `eveStopPhaseLoop` independent of the oracle `H`. -/
@[expose] def eveStopPhaseValid [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (fuel : ℕ) (E0 E : ROCache Query Digest) (ab : Bool) : Prop :=
  evePhaseValid (fun E => if stop E then none else pick E) fuel E0 E ∧ ab = stop E

/-- Split a conjunctive prefix-fiber sum on `E0` by the answer `H q = d`. -/
private theorem fullPrefix_fiber_split_query_and (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none)
    (Q : ROCache Query Digest → (Query → Digest) → (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (w : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
        Q (Function.update E0 q (some (H q))) H x then w x else 0) =
    ∑ d : Digest, ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H (Function.update E0 q (some d)) ∧
        truncateTranscript hk T = T_k ∧ Q (Function.update E0 q (some d)) H x
        then w x else 0 := by
  classical
  have h1 := fullPrefix_fiber_split_query P k hk T_k E0 q hq
    (fun E x => if Q E x.1 x then w x else 0)
  refine Eq.trans ?_ (h1.trans ?_)
  · refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    by_cases hE : roAgreesCache H E0 <;> by_cases hT : truncateTranscript hk T = T_k <;>
      by_cases hQ : Q (Function.update E0 q (some (H q))) H (H, T, vA, vB) <;>
      simp [hE, hT, hQ]
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    by_cases hE : roAgreesCache H (Function.update E0 q (some d)) <;>
      by_cases hT : truncateTranscript hk T = T_k <;>
      by_cases hQ : Q (Function.update E0 q (some d)) H (H, T, vA, vB) <;>
      simp [hE, hT, hQ]

private theorem eveStopPhaseLoop_snd_of_stop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) (hs : stop E0 = true) :
    (eveStopPhaseLoop stop pick H fuel E0).2 = true := by
  cases fuel <;> simp [eveStopPhaseLoop, evePhaseLoop, hs]

private theorem eveStopPhaseLoop_stop_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (lam : ℝ) (fuel : ℕ) (E0 : ROCache Query Digest)
    (hstop : ∀ E, (∀ q d, E0 q = some d → E q = some d) → stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0)
    (hs : stop E0 = true) :
    open scoped Classical in
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (eveStopPhaseLoop stop pick H fuel E0).2 = true then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (Bad x ∧ (eveStopPhaseLoop stop pick H fuel E0).2 = true) then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  have h1 := hstop E0 (fun _ _ h => h) hs
  rw [realPrefixCacheProb] at h1
  refine le_trans (le_of_eq (congrArg (lam * ·) ?_)) (h1.trans_eq ?_)
  · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
    simp [eveStopPhaseLoop_snd_of_stop stop pick H fuel E0 hs]
  · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
    simp [eveStopPhaseLoop_snd_of_stop stop pick H fuel E0 hs]

/-- Extension-restricted single-phase stopping-time lemma: if every extension `E` of `E0`
satisfying `stop E` has conditional probability of `Bad` at least `lam`, then
`lam * Pr[stopped] ≤ Pr[Bad ∧ stopped]`. -/
theorem eveStopPhaseLoop_stopping_and_le_of_ext (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hstop : ∀ E, (∀ q d, E0 q = some d → E q = some d) → stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (eveStopPhaseLoop stop pick H fuel E0).2 = true then (μ x).toReal else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (Bad x ∧ (eveStopPhaseLoop stop pick H fuel E0).2 = true) then
          (μ x).toReal else 0 := by
  classical
  intro μ
  induction fuel generalizing E0 with
  | zero =>
    by_cases hs : stop E0 = true
    · exact eveStopPhaseLoop_stop_le P k hk T_k Bad stop pick lam 0 E0 hstop hs
    · simp [eveStopPhaseLoop, evePhaseLoop, hs]
  | succ fuel ih =>
    by_cases hs : stop E0 = true
    · exact eveStopPhaseLoop_stop_le P k hk T_k Bad stop pick lam (fuel + 1) E0 hstop hs
    · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
      cases hp : pick E0 with
      | none =>
        have h0 (H : Query → Digest) : (eveStopPhaseLoop stop pick H (fuel + 1) E0).2 = false := by
          simp [eveStopPhaseLoop, evePhaseLoop, hsf, hp]
        simp [h0]
      | some q =>
        by_cases hq : E0 q = none
        · have hstep (H) : (eveStopPhaseLoop stop pick H (fuel + 1) E0).2 =
              (eveStopPhaseLoop stop pick H fuel (Function.update E0 q (some (H q)))).2 := by
            simp [eveStopPhaseLoop, evePhaseLoop, hsf, hp, hq]
          have hih (d : Digest) := ih (Function.update E0 q (some d)) fun E hE hsE =>
            hstop E (fun y d' hy => by
              have hne : y ≠ q := fun heq => by
                rw [heq, hq] at hy
                cases hy
              exact hE y d' (by simp [Function.update_of_ne hne, hy])) hsE
          have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hih d
          rw [← Finset.mul_sum] at hsum
          refine (le_of_eq (congrArg (lam * ·) ?_)).trans (hsum.trans (le_of_eq ?_))
          · refine Eq.trans ?_ ((fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
              (fun E H _ => (eveStopPhaseLoop stop pick H fuel E).2 = true)
              (fun x => (μ x).toReal)).trans ?_)
            · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
              dsimp only
              rw [hstep H]
              split_ifs <;> rfl
            · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => ?_
              dsimp only
              split_ifs <;> rfl
          · symm
            refine Eq.trans ?_ ((fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
              (fun E H x => Bad x ∧ (eveStopPhaseLoop stop pick H fuel E).2 = true)
              (fun x => (μ x).toReal)).trans ?_)
            · refine Finset.sum_congr rfl fun ⟨H, _, _, _⟩ _ => ?_
              dsimp only
              rw [hstep H]
              split_ifs <;> rfl
            · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => ?_
              dsimp only
              split_ifs <;> rfl
        · have h0 (H) : (eveStopPhaseLoop stop pick H (fuel + 1) E0).2 = false := by
            simp [eveStopPhaseLoop, evePhaseLoop, hsf, hp, hq]
          simp [h0]

/-! ### Reachability, Extension, and Halting Properties -/

/-- Cache entries only grow along `eveStopPhaseValid`. -/
theorem eveStopPhaseValid_extends [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (fuel : ℕ) (E0 E : ROCache Query Digest) (ab : Bool)
    (h : eveStopPhaseValid stop pick fuel E0 E ab) :
    ∀ x d, E0 x = some d → E x = some d :=
  evePhaseValid_preserves (fun E => if stop E then none else pick E) fuel E0 E h.1

/-- Cache entries only grow during `eveStopPhaseLoop`. -/
theorem eveStopPhaseLoop_extends [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) :
    ∀ x d, E0 x = some d → (eveStopPhaseLoop stop pick H fuel E0).1 x = some d := by
  induction fuel generalizing E0 with
  | zero =>
    intro x d hx
    exact hx
  | succ fuel ih =>
    intro x d hx
    simp only [eveStopPhaseLoop, evePhaseLoop]
    split_ifs with hs
    · exact hx
    · cases pick E0 with
      | none => exact hx
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          refine ih (Function.update E0 q (some (H q))) x d ?_
          have hne : x ≠ q := fun h => by
            rw [h, hq] at hx
            cases hx
          simp [Function.update_of_ne hne, hx]
        · simp only [hq, ↓reduceIte]
          exact hx

/-- Exact characterization of `eveStopPhaseLoop`: output `(E, ab)` equals `eveStopPhaseLoop` iff
`(E, ab)` is valid and `H` agrees with `E`. -/
theorem eveStopPhaseLoop_eq_iff [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 E : ROCache Query Digest) (ab : Bool)
    (hE0 : roAgreesCache H E0) :
    eveStopPhaseLoop stop pick H fuel E0 = (E, ab) ↔
      eveStopPhaseValid stop pick fuel E0 E ab ∧ roAgreesCache H E := by
  simp only [eveStopPhaseLoop, eveStopPhaseValid, Prod.mk.injEq]
  constructor
  · rintro ⟨hE, hab⟩
    obtain ⟨hv, hAg⟩ :=
      (evePhaseLoop_eq_iff (fun E => if stop E then none else pick E) H fuel E0 E hE0).mp hE
    exact ⟨⟨hv, by rw [← hab, hE]⟩, hAg⟩
  · rintro ⟨⟨hv, hab⟩, hAg⟩
    have hE :=
      (evePhaseLoop_eq_iff (fun E => if stop E then none else pick E) H fuel E0 E hE0).mpr ⟨hv, hAg⟩
    exact ⟨hE, by rw [hE, ← hab]⟩

/-- When `eveStopPhaseLoop` terminates with `ab = false` and sufficient fuel, `stop E = false` and
no uncached query is picked. -/
theorem eveStopPhaseLoop_halted [Fintype Query] [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel)
    (hnotAb : (eveStopPhaseLoop stop pick H fuel E0).2 = false) :
    let E := (eveStopPhaseLoop stop pick H fuel E0).1
    stop E = false ∧ ∀ q, pick E = some q → E q ≠ none := by
  intro E
  refine ⟨hnotAb, fun q hq => ?_⟩
  have hs : stop (evePhaseLoop (fun E' => if stop E' then none else pick E') H fuel E0) = false :=
    hnotAb
  have hp : pick (evePhaseLoop (fun E' => if stop E' then none else pick E') H fuel E0) = some q :=
    hq
  exact evePhaseLoop_halted (fun E' => if stop E' then none else pick E') H fuel E0 hfuel q
    (by simp [hs, hp])

/-- First projection of `eveStopPhaseLoop` equals `evePhaseLoop` with guarded picker. -/
theorem eveStopPhaseLoop_fst_eq_evePhaseLoop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) :
    (eveStopPhaseLoop stop pick H fuel E0).1 =
      evePhaseLoop (fun E => if stop E then none else pick E) H fuel E0 :=
  rfl

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
