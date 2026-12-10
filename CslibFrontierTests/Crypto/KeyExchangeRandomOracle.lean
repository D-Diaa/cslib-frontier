/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.MerklePuzzles
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.Model
public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog

import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.NormNum

/-!
# Tests and Non-Vacuity Witnesses for Random-Oracle Key Exchange Core

Concrete and boundary checks for `OracleLog`, `Model`, and `MerklePuzzles`:

* Merkle's Puzzles (`merklePuzzles16`, `merklePuzzles_concrete_16_4`): `N = 16, q = 4`, verifying
  honest agreement `175 / 256 ≥ 1 / 2`, query-hit bound `≤ t / 16`, distinguishing bound
  `≤ t / 16`, and boundary cases `(N = 1, q = 0)`, `(N = 1, q = 1)`, and `t = 0`.
* `HasIntersection` and `roAgreesCache_prob_toReal` on concrete `Fin 2 → Bool` caches/logs.
* Concrete `0`-round protocol checking `toKeyExchange.Correct`, `agreementProb = 1`, and
  `eve_key_recovery_ge` with the empty-cache eavesdropper.
* Concrete `1`-round seminormal protocol checking `IsSeminormal`, `totalBudget = 2`,
  `toKeyExchange.Correct`, and `agreementProb = 1`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.Crypto.KeyExchangeRandomOracle

open Cslib Cslib.Probability Cslib.Crypto.KeyExchange.RandomOracle Finset

/-! ### Merkle's Puzzles Concrete & Boundary Witnesses -/

/-- Concrete Merkle's Puzzles instance with `N = 16` puzzles and `q = 4` queries per party. -/
theorem merklePuzzles16 : MerklePuzzles 16 4 where
  pos_N := by omega
  le_N := by omega

/-- Concrete non-vacuity witness for Merkle's Puzzles (`N = 16, q = 4`):
honest agreement is `175 / 256 ≥ 1 / 2`, while any `t`-query eavesdropper hits the planted puzzle
and distinguishes real vs. dummy oracles with advantage at most `t / 16`. -/
theorem merklePuzzles_concrete_16_4 {Digest : Type} [Fintype Digest] [Nonempty Digest]
    (eve : ProbOracleComp (ROSpec (Fin 16) Digest) Bool) (t : ℕ) (ht : eve.IsQueryBounded t) :
    merklePuzzlesAgreeProb merklePuzzles16 = 175 / 256 ∧
      merklePuzzlesAgreeProb merklePuzzles16 ≥ 1 / 2 ∧
      (((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
        (PMF.uniformOfFintype Digest).bind fun kStar =>
          ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
            (fun _ => none, false)).toOuterMeasure
              {x | let (_, (_, hit)) := x; hit = true}).toReal ≤
        (t : ℝ) / 16 ∧
      |(((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
          (PMF.uniformOfFintype Digest).bind fun kStar =>
            (ProbOracleComp.runWith (merkleRealHandler iStar kStar) eve
              (fun _ => none, false)).map Prod.fst) true).toReal -
        (((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
          (ProbOracleComp.runWith (merkleDummyHandler iStar) eve
            (fun _ => none, false)).map Prod.fst) true).toReal| ≤
        (t : ℝ) / 16 := by
  have heq : merklePuzzlesAgreeProb merklePuzzles16 = 175 / 256 := by
    rw [merklePuzzles_agreement_eq merklePuzzles16]
    norm_num
  refine ⟨heq, merklePuzzles_agreement_ge_half merklePuzzles16 (by omega), ?_, ?_⟩
  · simpa using merklePuzzles_eve_hit_le (N := 16) (by omega) eve t ht
  · simpa using merklePuzzles_eve_distinguish_le (N := 16) (by omega) eve t ht

/-- Boundary Merkle's Puzzles cases: `q = 0` yields agreement `0`; `N = 1, q = 1` yields `1`. -/
theorem merklePuzzles_boundary :
    merklePuzzlesAgreeProb (⟨by omega, by omega⟩ : MerklePuzzles 1 0) = 0 ∧
      merklePuzzlesAgreeProb (⟨by omega, by omega⟩ : MerklePuzzles 1 1) = 1 := by
  constructor <;> [rw [merklePuzzles_agreement_eq]; rw [merklePuzzles_agreement_eq]] <;> norm_num

/-- A `0`-query pure eavesdropper has `0` distinguishing advantage against Merkle's Puzzles. -/
theorem merklePuzzles_zero_query_distinguish :
    |(((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
        (PMF.uniformOfFintype Bool).bind fun kStar =>
          (ProbOracleComp.runWith (merkleRealHandler iStar kStar)
            (pure true : ProbOracleComp (ROSpec (Fin 16) Bool) Bool)
            (fun _ => none, false)).map Prod.fst) true).toReal -
      (((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
        (ProbOracleComp.runWith (merkleDummyHandler iStar)
          (pure true : ProbOracleComp (ROSpec (Fin 16) Bool) Bool)
          (fun _ => none, false)).map Prod.fst) true).toReal| = 0 := by
  have hle := merklePuzzles_eve_distinguish_le (N := 16) (by omega)
    (pure true : ProbOracleComp (ROSpec (Fin 16) Bool) Bool) 0
    (OracleComp.IsCostBounded.pure true 0)
  rw [Nat.cast_zero, zero_div] at hle
  exact le_antisymm hle (abs_nonneg _)

/-! ### OracleLog Concrete Checks -/

/-- `HasIntersection` separates covered vs. uncovered intersection queries on `Fin 2`. -/
theorem hasIntersection_concrete :
    HasIntersection ({(0 : Fin 2)} : Finset (Fin 2)) {0} ∅ ∧
      ¬ HasIntersection ({(0 : Fin 2)} : Finset (Fin 2)) {0} {0} := by
  constructor
  · exact ⟨0, by simp, by simp, by simp⟩
  · rw [not_hasIntersection_iff_inter_subset]
    simp

/-- Cache agreement probability for a singleton cache on `Fin 2 → Bool` equals `1 / 2`. -/
theorem roAgreesCache_singleton_prob :
    ((roUniformOracle (Fin 2) Bool).toOuterMeasure
      {H | roAgreesCache H (fun x : Fin 2 => if x = 0 then some true else none)}).toReal =
    1 / 2 := by
  rw [roAgreesCache_prob_toReal]
  have hdom : roCacheDom (fun x : Fin 2 => if x = 0 then some true else none) = {0} := by
    ext x
    fin_cases x <;> simp [roCacheDom]
  rw [hdom, Finset.card_singleton, Fintype.card_bool]
  norm_num

/-! ### Concrete `0`-Round and `1`-Round `ROMKeyAgreement` Protocols -/

/-- Trivial `0`-round protocol outputting constant shared key `true : Bool`. -/
abbrev trivialROKA : ROMKeyAgreement (Fin 2) Bool Bool Bool where
  rounds := 0
  speaker r := r.elim0
  StateA := Bool
  StateB := Bool
  initA := true
  initB := true
  aliceStep r := r.elim0
  bobStep r := r.elim0
  aliceKey _ _ := true
  bobKey _ _ := true
  stepBound r := r.elim0
  aliceStep_bounded r := r.elim0
  bobStep_bounded r := r.elim0

/-- `trivialROKA` satisfies `KeyExchange.Correct`, `agreementProb = 1`, and full `1`-recovery by
the empty-cache eavesdropper via `eve_key_recovery_ge`. -/
theorem trivialROKA_properties :
    trivialROKA.totalBudget = 0 ∧
      trivialROKA.toKeyExchange.Correct ∧
      trivialROKA.agreementProb = 1 ∧
      let μ := trivialROKA.fullPrefixLaw trivialROKA.rounds le_rfl
      (∑ x, let (H, T, vA, vB) := x
        (μ (H, T, vA, vB)).toReal *
          trivialROKA.alicePosteriorKeyProb (fun _ => none) T
            (trivialROKA.bobKey vB.lastState (List.ofFn T))) ≥ 1 := by
  have hcorr : trivialROKA.toKeyExchange.Correct := by
    intro _ out hout
    simp only [ROMKeyAgreement.toKeyExchange, ROMKeyAgreement.jointFullLaw,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, rfl⟩
    rfl
  have hagree : trivialROKA.agreementProb = 1 :=
    (ROMKeyAgreement.toKeyExchange_correct_iff trivialROKA).mp hcorr
  refine ⟨by decide, hcorr, hagree, ?_⟩
  classical
  intro μ
  have hrec := ROMKeyAgreement.eve_key_recovery_ge trivialROKA (fun _ _ _ => none)
    (fun _ E => E = fun _ => none)
    (fun _ _ E => ⟨by rintro h; exact ⟨h.symm, fun _ _ hx => by rw [← h] at hx; cases hx⟩,
      fun ⟨h, _⟩ => h.symm⟩)
  dsimp only at hrec
  have hzero1 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        (if HasIntersection vA.queries vB.queries
          (roCacheDom (Query := Fin 2) (Digest := Bool) fun _ => none) then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    have hq : vA.queries = ∅ := by
      simp [ROMKeyAgreement.AliceRun.queries, ROMKeyAgreement.AliceRun.allLog, roLogQueries]
    have hni : ¬ HasIntersection vA.queries vB.queries
        (roCacheDom (Query := Fin 2) (Digest := Bool) fun _ => none) := by
      simp [HasIntersection, hq]
    simp [hni]
  have hzero2 : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        trivialROKA.indepIntersectionCondProb (fun _ => none) T vB) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with ⟨H, T, vA, vB⟩
    have hi : trivialROKA.indepIntersectionCondProb (fun _ => none) T vB = 0 := by
      unfold ROMKeyAgreement.indepIntersectionCondProb
      dsimp only
      split_ifs
      · rfl
      · rw [Finset.sum_eq_zero fun vA' _ => ?_, zero_div]
        have hq : vA'.queries = ∅ := by
          simp [ROMKeyAgreement.AliceRun.queries, ROMKeyAgreement.AliceRun.allLog, roLogQueries]
        simp [HasIntersection, hq]
    simp [hi]
  have hsum1 : (∑ x, (μ x).toReal) = 1 := by
    have h1 : (∑ x, μ x) = 1 := by simpa [tsum_fintype] using μ.tsum_coe
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
  have hpA : (∑ x, let (H, T, vA, vB) := x
      (μ (H, T, vA, vB)).toReal *
        (if trivialROKA.aliceKey vA.lastState (List.ofFn T) =
            trivialROKA.bobKey vB.lastState (List.ofFn T) then 1 else 0)) = 1 := by
    simpa [trivialROKA] using hsum1
  rw [hpA, hzero1, hzero2] at hrec
  simpa using hrec

/-- Alice's turn-0 step for the concrete 1-round protocol: sample `x : Fin 4`, query `H(x)`. -/
def oneRoundAliceStep : ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.sample (OracleComp.query 3) >>= fun x =>
    ProbOracleComp.query x >>= fun d => pure (x, d)

/-- Bob's turn-1 step for the concrete 1-round protocol: query `H(pref.headD 0)`. -/
def oneRoundBobStep (pref : List (Fin 4)) :
    ProbOracleComp (ROSpec (Fin 4) (Fin 2)) (Fin 4 × Fin 2) :=
  ProbOracleComp.query (pref.headD 0) >>= fun d => pure (0, d)

/-- Concrete 1-round (2-turn) seminormal ROM key-agreement protocol over `Fin 4 → Fin 2`. -/
abbrev concreteOneRoundROKA : ROMKeyAgreement (Fin 4) (Fin 2) (Fin 4) (Fin 2) where
  rounds := 2
  speaker r := r.val == 1
  StateA := Fin 2
  StateB := Fin 2
  initA := 0
  initB := 0
  aliceStep _ _ _ := oneRoundAliceStep
  bobStep _ _ pref := oneRoundBobStep pref
  aliceKey s _ := s
  bobKey s _ := s
  stepBound _ := 1
  aliceStep_bounded _ _ _ _ := by
    have h0 : (ProbOracleComp.sample (spec := ROSpec (Fin 4) (Fin 2))
        (OracleComp.query 3)).IsQueryBounded 0 :=
      ProbOracleComp.IsQueryBounded.sample (OracleComp.query 3)
    have h1 : ∀ x : Fin 4, (ProbOracleComp.query (spec := ROSpec (Fin 4) (Fin 2)) x >>=
        fun d => pure (x, d)).IsQueryBounded 1 := fun x => by
      simpa using (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) x).bind
        fun d => OracleComp.IsCostBounded.pure (x, d) 0
    simpa [oneRoundAliceStep] using h0.bind h1
  bobStep_bounded _ _ pref _ := by
    simpa [oneRoundBobStep] using
      (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 4) (Fin 2)) (pref.headD 0)).bind
        fun d => OracleComp.IsCostBounded.pure ((0 : Fin 4), d) 0

private theorem oneRoundAliceStep_support (H : Fin 4 → Fin 2)
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈ (roRunLog H oneRoundAliceStep).support) :
    s = H m := by
  unfold oneRoundAliceStep roRunLog at hmem
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨⟨x, tr1⟩, _, h2⟩
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, roLogHandler,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at h2
  dsimp only at h2
  rcases Prod.mk.inj h2 with ⟨h1, _⟩
  rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
  rfl

private theorem oneRoundBobStep_support (H : Fin 4 → Fin 2) (pref : List (Fin 4))
    {m : Fin 4} {s : Fin 2} {tr : List (Fin 4 × Fin 2)}
    (hmem : ((m, s), tr) ∈ (roRunLog H (oneRoundBobStep pref)).support) :
    s = H (pref.headD 0) := by
  unfold oneRoundBobStep roRunLog at hmem
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, roLogHandler,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hmem
  dsimp only at hmem
  rcases Prod.mk.inj hmem with ⟨h1, _⟩
  exact (Prod.mk.inj h1).2

/-- `concreteOneRoundROKA` is seminormal with `totalBudget = 2`, satisfies `KeyExchange.Correct`,
and achieves `agreementProb = 1`. -/
theorem concreteOneRoundROKA_properties :
    concreteOneRoundROKA.IsSeminormal ∧
      concreteOneRoundROKA.totalBudget = 2 ∧
      concreteOneRoundROKA.toKeyExchange.Correct ∧
      concreteOneRoundROKA.agreementProb = 1 := by
  have hcorr : concreteOneRoundROKA.toKeyExchange.Correct := by
    intro _ out hout
    simp only [ROMKeyAgreement.toKeyExchange, ROMKeyAgreement.jointFullLaw,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hout
    rcases hout with ⟨⟨T, vA, vB⟩, ⟨H, _, hrun⟩, rfl⟩
    rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_bind_iff] at hrun
    dsimp only at hrun
    rcases hrun with ⟨⟨T1, vA1, vB1⟩, h1, h2⟩
    simp only [beq_self_eq_true, Bool.true_eq_false, ↓reduceDIte, PMF.mem_support_map_iff] at h2
    rcases h2 with ⟨⟨⟨m1, sB1⟩, tr1⟩, hbob, heq1⟩
    have hsB : sB1 = H ((List.ofFn T1).headD 0) := oneRoundBobStep_support H _ hbob
    rw [ROMKeyAgreement.execPrefix.eq_def, PMF.mem_support_bind_iff] at h1
    dsimp only at h1
    rcases h1 with ⟨⟨T0, vA0, vB0⟩, _, h0⟩
    simp only [show (0 == 1) = false from rfl, ↓reduceDIte, PMF.mem_support_map_iff] at h0
    rcases h0 with ⟨⟨⟨m0, sA0⟩, tr0⟩, halice, heq0⟩
    have hsA : sA0 = H m0 := oneRoundAliceStep_support H halice
    rcases Prod.mk.inj heq1 with ⟨rfl, hv1⟩
    rcases Prod.mk.inj hv1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj heq0 with ⟨rfl, hv0⟩
    rcases Prod.mk.inj hv0 with ⟨rfl, _⟩
    dsimp only [concreteOneRoundROKA] at hsB ⊢
    simp [ROMKeyAgreement.AliceRun.lastState, ROMKeyAgreement.AliceRun.snoc,
      ROMKeyAgreement.BobRun.lastState, ROMKeyAgreement.BobRun.snoc, hsA, hsB, Fin.snoc]
  exact ⟨fun _ => le_rfl, by decide, hcorr,
    (ROMKeyAgreement.toKeyExchange_correct_iff concreteOneRoundROKA).mp hcorr⟩

end CslibFrontierTests.Crypto.KeyExchangeRandomOracle
