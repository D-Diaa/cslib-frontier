/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Birthday Subset-Hit and Planted-Point Random-Oracle Bounds (Merkle Puzzles Preliminaries)

This module formalizes standalone preliminary building blocks toward the Merkle Puzzles
random-oracle key-agreement optimality roadmap in `KeyExchange/RandomOracle` (without yet
instantiating `ROMKeyAgreement` or modeling public puzzle-tag transcripts):

- **Birthday subset-hit bounds (`birthdaySubsetJoint`, `birthdaySubsetHitProb`)**:
  Alice draws a uniformly random `q`-element subset `S_A ⊆ Fin N` and Bob draws `q` independent
  uniform indices `b : Fin q → Fin N` (`q ≤ N`):
  - Exact hit probability (`birthdaySubsetHitProb_eq`):
    `birthdaySubsetHitProb N q hle = 1 - (1 - q / N) ^ q`.
  - Lower bounds (`birthdaySubsetHitProb_ge`, `birthdaySubsetHitProb_ge_half`):
    `birthdaySubsetHitProb N q hle ≥ 1 - (1 - 1 / N) ^ (q ^ 2)`, and whenever `N ≤ q ^ 2`,
    `birthdaySubsetHitProb N q hle ≥ 1 / 2`.
- **Planted-point random-oracle hitting and ROR bounds (`plantedPoint_hit_le`,
  `plantedPoint_ror_distinguish_le`)**: against a uniformly planted index `iStar : Fin N` and
  uniform key `kStar : Digest` in a lazy random oracle `Fin N → Digest`, any `t`-query adaptive
  adversary `eve : Digest → ProbOracleComp (ROSpec (Fin N) Digest) Bool` hits `iStar` with
  probability at most `t / N` and distinguishes `(iStar, kStar)` from `(iStar, kRand)` against a
  pure lazy random oracle with advantage at most `t / N` (proved via
  `ProbOracleComp.IdenticalUntilBad`).

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. C. Merkle, *Secure communications over insecure channels*][Merkle1978], Communications of
  the ACM, 21(4):294–299, 1978, doi:10.1145/359460.359473.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Birthday Subset-Hit Probability -/

/-- Type of `q`-element subsets of `Fin N`. -/
abbrev BirthdaySubsetChoice (N q : ℕ) : Type :=
  {S : Finset (Fin N) // S.card = q}

/-- Type of `q` independent uniform draws in `Fin N`. -/
abbrev BirthdayDrawChoice (N q : ℕ) : Type :=
  Fin q → Fin N

private theorem birthdaySubsetChoice_nonempty {N q : ℕ} (hq : q ≤ N) :
    Nonempty (BirthdaySubsetChoice N q) := by
  have hcard : q ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hq
  rcases Finset.exists_subset_card_eq hcard with ⟨S, _, hSc⟩
  exact ⟨⟨S, hSc⟩⟩

private theorem birthdayDrawChoice_nonempty {N q : ℕ} [NeZero N] :
    Nonempty (BirthdayDrawChoice N q) :=
  ⟨fun _ => 0⟩

/-- Joint uniform distribution of a `q`-subset `S` and `q` independent draws `b : Fin q → Fin N`. -/
noncomputable def birthdaySubsetJoint (N q : ℕ) [NeZero N] (hle : q ≤ N) :
    PMF (BirthdaySubsetChoice N q × BirthdayDrawChoice N q) :=
  haveI : Nonempty (BirthdaySubsetChoice N q) := birthdaySubsetChoice_nonempty hle
  haveI : Nonempty (BirthdayDrawChoice N q) := birthdayDrawChoice_nonempty
  PMF.uniformOfFintype (BirthdaySubsetChoice N q × BirthdayDrawChoice N q)

/-- Event that at least one of the `q` draws `b j` falls in the `q`-subset `S`. -/
@[expose] def birthdaySubsetHit {N q : ℕ}
    (p : BirthdaySubsetChoice N q × BirthdayDrawChoice N q) : Prop :=
  ∃ j : Fin q, p.2 j ∈ p.1.val

/-- Probability that `q` uniform draws in `Fin N` hit a uniform `q`-subset. -/
@[expose] noncomputable def birthdaySubsetHitProb (N q : ℕ) [NeZero N] (hle : q ≤ N) : ℝ :=
  ((birthdaySubsetJoint N q hle).toOuterMeasure {p | birthdaySubsetHit p}).toReal

/-- Number of draw tuples `b : Fin q → Fin N` avoiding a fixed `q`-subset `S`. -/
private theorem card_draws_avoiding {N q : ℕ} (S : Finset (Fin N)) (hS : S.card = q) :
    (Finset.univ.filter fun b : BirthdayDrawChoice N q => ∀ j : Fin q, b j ∉ S).card =
      (N - q) ^ q := by
  have hcompl : (Finset.univ.filter fun x : Fin N => x ∉ S).card = N - q := by
    rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hS]
  have hpi : (Finset.univ.filter fun b : BirthdayDrawChoice N q => ∀ j : Fin q, b j ∉ S) =
      Fintype.piFinset fun _ : Fin q => Finset.univ.filter fun x : Fin N => x ∉ S := by
    ext b; simp [Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcompl]

/-- Exact probability that `q` uniform draws avoid a uniform `q`-subset. -/
private theorem birthdaySubsetHit_miss_eq {N q : ℕ} [NeZero N] (hle : q ≤ N) :
    ((birthdaySubsetJoint N q hle).toOuterMeasure {p | ¬ birthdaySubsetHit p}).toReal =
      (1 - (q : ℝ) / (N : ℝ)) ^ q := by
  classical
  have : Nonempty (BirthdaySubsetChoice N q) := birthdaySubsetChoice_nonempty hle
  have : Nonempty (BirthdayDrawChoice N q) := birthdayDrawChoice_nonempty
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine (Finset.sum_congr rfl (g := fun p : BirthdaySubsetChoice N q × BirthdayDrawChoice N q =>
      if ∀ j : Fin q, p.2 j ∉ p.1.val then
        ((Fintype.card (BirthdaySubsetChoice N q) : ℝ) * (N : ℝ) ^ q)⁻¹ else 0)
      fun p _ => ?_).trans ?_
  · simp only [Set.mem_ofPred_eq, birthdaySubsetHit, not_exists, birthdaySubsetJoint,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    split_ifs <;> rfl
  rw [Fintype.sum_prod_type]
  have hinner (S : BirthdaySubsetChoice N q) :
      (∑ b : BirthdayDrawChoice N q, if ∀ j : Fin q, b j ∉ S.val then
        ((Fintype.card (BirthdaySubsetChoice N q) : ℝ) * (N : ℝ) ^ q)⁻¹ else 0) =
      ((N - q : ℕ) : ℝ) ^ q *
        ((Fintype.card (BirthdaySubsetChoice N q) : ℝ) * (N : ℝ) ^ q)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_draws_avoiding S.val S.property,
      Nat.cast_pow]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hApos : (0 : ℝ) < Fintype.card (BirthdaySubsetChoice N q) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsub : ((N - q : ℕ) : ℝ) / (N : ℝ) = 1 - (q : ℝ) / (N : ℝ) := by
    rw [Nat.cast_sub hle, sub_div, div_self hNpos.ne']
  rw [← hsub, div_pow]
  field_simp [hApos.ne', hNpos.ne']

/-- **Exact Birthday Subset-Hit Probability**:
`birthdaySubsetHitProb N q hle = 1 - (1 - q / N) ^ q`. -/
theorem birthdaySubsetHitProb_eq {N q : ℕ} [NeZero N] (hle : q ≤ N) :
    birthdaySubsetHitProb N q hle = 1 - (1 - (q : ℝ) / (N : ℝ)) ^ q := by
  let S : Set (BirthdaySubsetChoice N q × BirthdayDrawChoice N q) := {p | birthdaySubsetHit p}
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (birthdaySubsetJoint N q hle) S
  have hcompl : Sᶜ = {p | ¬ birthdaySubsetHit p} := rfl
  rw [hcompl, birthdaySubsetHit_miss_eq hle] at hadd
  unfold birthdaySubsetHitProb; linarith

/-- **Birthday Subset-Hit Lower Bound**:
`birthdaySubsetHitProb N q hle ≥ 1 - (1 - 1 / N) ^ (q ^ 2)`. -/
theorem birthdaySubsetHitProb_ge {N q : ℕ} [NeZero N] (hle : q ≤ N) :
    birthdaySubsetHitProb N q hle ≥ 1 - (1 - 1 / (N : ℝ)) ^ (q ^ 2) := by
  rw [birthdaySubsetHitProb_eq hle]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h1 : 1 - (q : ℝ) / (N : ℝ) ≤ (1 - 1 / (N : ℝ)) ^ q := by
    have hbern := one_add_mul_le_pow (a := -(1 / (N : ℝ))) (by
      linarith [(div_le_one hNpos).mpr hN1]) q
    simpa [sub_eq_add_neg, mul_neg, div_eq_mul_inv] using hbern
  have hnn : 0 ≤ 1 - (q : ℝ) / (N : ℝ) := by
    have hqle : (q : ℝ) ≤ N := by exact_mod_cast hle
    linarith [(div_le_one hNpos).mpr hqle]
  have hpow : (1 - (q : ℝ) / (N : ℝ)) ^ q ≤ (1 - 1 / (N : ℝ)) ^ (q ^ 2) := by
    calc (1 - (q : ℝ) / (N : ℝ)) ^ q
        ≤ ((1 - 1 / (N : ℝ)) ^ q) ^ q := pow_le_pow_left₀ hnn h1 q
      _ = (1 - 1 / (N : ℝ)) ^ (q * q) := (pow_mul _ q q).symm
      _ = (1 - 1 / (N : ℝ)) ^ (q ^ 2) := by rw [sq]
  linarith

/-- Whenever `N ≤ q ^ 2`, `q` uniform draws hit a uniform `q`-subset with probability `≥ 1 / 2`. -/
theorem birthdaySubsetHitProb_ge_half {N q : ℕ} [NeZero N] (hle : q ≤ N) (hsq : N ≤ q ^ 2) :
    birthdaySubsetHitProb N q hle ≥ 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hbase_nn : 0 ≤ 1 - 1 / (N : ℝ) := by linarith [(div_le_one hNpos).mpr hN1]
  have hexp : 1 - 1 / (N : ℝ) ≤ Real.exp (-(1 / (N : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (N : ℝ)))]
  have hpow : (1 - 1 / (N : ℝ)) ^ (q ^ 2) ≤ Real.exp (-1) := by
    calc (1 - 1 / (N : ℝ)) ^ (q ^ 2)
        ≤ (Real.exp (-(1 / (N : ℝ)))) ^ (q ^ 2) := pow_le_pow_left₀ hbase_nn hexp (q ^ 2)
      _ = Real.exp ((q ^ 2 : ℕ) * (-(1 / (N : ℝ)))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (-1) := by
          apply Real.exp_le_exp.mpr
          have hsqR : (N : ℝ) ≤ (q ^ 2 : ℕ) := by exact_mod_cast hsq
          have hdiv : (1 : ℝ) ≤ ((q ^ 2 : ℕ) : ℝ) / (N : ℝ) := (one_le_div hNpos).mpr hsqR
          linarith [show ((q ^ 2 : ℕ) : ℝ) * (-(1 / (N : ℝ))) =
            -(((q ^ 2 : ℕ) : ℝ) / (N : ℝ)) by ring]
  have hhalf := Real.exp_neg_one_lt_half
  linarith [birthdaySubsetHitProb_ge hle]

/-! ### Planted-Point Random-Oracle Query and ROR Distinguishing Bounds -/

/-- Planted-point real oracle handler: answers `iStar` with planted digest `kStar` (recording it in
the cache) and sets `bad := true`, while answering all other indices uniformly and lazily. -/
@[expose] noncomputable def plantedPointRealHandler {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] (iStar : Fin N) (kStar : Digest) :
    (q : Fin N) → StateT (ROCache (Fin N) Digest × Bool) PMF Digest :=
  OracleComp.withBadFlag fun q c =>
    if q = iStar then PMF.pure (kStar, (Function.update c iStar (some kStar), true))
    else (Cslib.RandomOracle.answer (Function.const _ (PMF.uniformOfFintype Digest)) q c).map
      fun (d, c') => (d, (c', false))

/-- Ideal lazy random-oracle handler: ignores `iStar` and `kStar` when answering queries (pure
lazy random oracle), while still latching `bad := true` if `q = iStar`. -/
@[expose] noncomputable def plantedPointDummyHandler {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] (iStar : Fin N) :
    (q : Fin N) → StateT (ROCache (Fin N) Digest × Bool) PMF Digest :=
  OracleComp.withBadFlag fun q c =>
    (Cslib.RandomOracle.answer (Function.const _ (PMF.uniformOfFintype Digest)) q c).map
      fun (d, c') => (d, (c', decide (q = iStar)))

/-- `plantedPointRealHandler` and `plantedPointDummyHandler` are `ProbOracleComp.IdenticalUntilBad`
for `OracleComp.FlagBad`. -/
theorem plantedPoint_identicalUntilBad {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] (iStar : Fin N) (kStar : Digest) :
    ProbOracleComp.IdenticalUntilBad (plantedPointRealHandler iStar kStar)
      (plantedPointDummyHandler iStar) OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q c a c' => ?_
  by_cases hq : q = iStar
  · simp [hq, PMF.map_apply]
  · simp [hq]

/-- Any supported cache produced by a `t`-query `ProbOracleComp` against lazy `answer` has domain
size at most `t`. -/
private theorem plantedPoint_dummy_cache_card_le {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest]
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (t : ℕ) (ht : eve.IsQueryBounded t)
    (x : α × ROCache (Fin N) Digest)
    (hx : x ∈ (ProbOracleComp.runWith
      (Cslib.RandomOracle.answer (Function.const _ (PMF.uniformOfFintype Digest)))
      eve (fun _ => none)).support) :
    (roCacheDom x.2).card ≤ t := by
  let dist : Fin N → PMF Digest := Function.const _ (PMF.uniformOfFintype Digest)
  rw [← Cslib.RandomOracle.ofList_nil (Query := Fin N) (Value := Digest),
    ← Cslib.RandomOracle.run_interpret_memoize_prob dist eve [],
    PMF.mem_support_map_iff] at hx
  rcases hx with ⟨⟨res, cache'⟩, hmem, heq⟩
  have hlen := (Cslib.RandomOracle.memoize_cache_bounds_prob dist eve (fun _ => 0) t 0 ht
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) eve) [] cache' res hmem).1
  have hcard : (roCacheDom (Cslib.RandomOracle.ofList cache')).card ≤ cache'.length := by
    refine le_trans (Finset.card_le_card fun q hq => ?_)
      (Cslib.RandomOracle.card_filter_lookup_isSome_le cache')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩
  rw [← congrArg Prod.snd heq]
  exact hcard.trans (by simpa using hlen)

/-- Relate `plantedPointDummyHandler iStar` hitting `FlagBad` to `(c iStar).isSome` in the
`iStar`-free lazy oracle run. -/
private theorem plantedPoint_dummy_hit_eq_isSome {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest]
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (iStar : Fin N) :
    (ProbOracleComp.runWith (plantedPointDummyHandler iStar) eve
        (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} =
      (ProbOracleComp.runWith
        (Cslib.RandomOracle.answer (Function.const _ (PMF.uniformOfFintype Digest)))
        eve (fun _ => none)).toOuterMeasure {x | (x.2 iStar).isSome} := by
  have hmap := ProbOracleComp.runWith_map_state
    (Cslib.RandomOracle.answer (Function.const _ (PMF.uniformOfFintype Digest)))
    (plantedPointDummyHandler iStar) (fun c => (c, (c iStar).isSome))
    (fun q c => by
      simp only [plantedPointDummyHandler, OracleComp.withBadFlag]
      cases h : c q with
      | some d =>
        rw [Cslib.RandomOracle.answer_of_some _ _ _ _ h]
        simp only [PMF.pure_map]
        rcases eq_or_ne q iStar with rfl | hne
        · simp [h]
        · simp [hne]
      | none =>
        rw [Cslib.RandomOracle.answer_of_none _ _ _ h]
        simp only [PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · _) (funext fun d => ?_)
        rcases eq_or_ne q iStar with rfl | hne
        · simp
        · simp [Function.update_of_ne (Ne.symm hne), hne])
    eve (fun _ => none)
  simp only [Option.isSome_none] at hmap
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  rfl

/-- Average dummy-game hit probability in `ℝ≥0∞` over a uniform planted index `iStar : Fin N`
is bounded by `t / N`. -/
private theorem plantedPoint_dummy_avg_hit_ennreal_le {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest] [NeZero N]
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (t : ℕ) (ht : eve.IsQueryBounded t) :
    ((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
      ProbOracleComp.runWith (plantedPointDummyHandler iStar) eve
        (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      (t : ℝ≥0∞) / (N : ℝ≥0∞) := by
  let ρ := ProbOracleComp.runWith
    (Cslib.RandomOracle.answer (Function.const _ (PMF.uniformOfFintype Digest)))
    eve (fun _ => none)
  have hsum : ∑ iStar : Fin N, ρ.toOuterMeasure {x | (x.2 iStar).isSome} ≤ (t : ℝ≥0∞) := by
    have h1 (iStar : Fin N) :
        ρ.toOuterMeasure {x | (x.2 iStar).isSome} =
          ∑' x, if (x.2 iStar).isSome then ρ x else 0 := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun x => by simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    simp_rw [h1, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    calc ∑' x, ∑ iStar : Fin N, (if (x.2 iStar).isSome then ρ x else 0)
        ≤ ∑' x, ρ x * (t : ℝ≥0∞) := tsum_le_tsum fun x => by
          by_cases hx : x ∈ ρ.support
          · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_comm]
            have hle : (Finset.univ.filter fun iStar : Fin N =>
                ((x.2 iStar).isSome : Prop)).card ≤ t := by
              refine (Finset.card_le_card fun q hq => ?_).trans
                (plantedPoint_dummy_cache_card_le eve t ht x hx)
              simpa [roCacheDom] using hq
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) zero_le
          · have hx0 : ρ x = 0 := not_not.mp (mt (PMF.mem_support_iff ρ x).mp hx)
            simp [hx0]
      _ = (t : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, ρ.tsum_coe, one_mul]
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  simp_rw [plantedPoint_dummy_hit_eq_isSome eve, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ← Finset.mul_sum]
  rw [ENNReal.div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum zero_le

/-- **Planted-Point Random-Oracle Hit Bound**: against a uniformly planted index and digest
`(iStar, kStar)` in `Fin N × Digest`, any adaptive `t`-query program queries `iStar` with
probability at most `t / N`. -/
theorem plantedPoint_hit_le {N : ℕ} {Digest α : Type}
    [Fintype Digest] [Nonempty Digest] [NeZero N]
    (eve : ProbOracleComp (ROSpec (Fin N) Digest) α) (t : ℕ) (ht : eve.IsQueryBounded t) :
    (((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
      (PMF.uniformOfFintype Digest).bind fun kStar =>
        ProbOracleComp.runWith (plantedPointRealHandler iStar kStar) eve
          (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2}).toReal ≤
      (t : ℝ) / (N : ℝ) := by
  have heq : ((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
      (PMF.uniformOfFintype Digest).bind fun kStar =>
        ProbOracleComp.runWith (plantedPointRealHandler iStar kStar) eve
          (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} =
      ((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
        ProbOracleComp.runWith (plantedPointDummyHandler iStar) eve
          (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} := by
    simp only [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun iStar => congrArg _ ?_
    simp_rw [fun kStar =>
      (plantedPoint_identicalUntilBad iStar kStar).bad_eq eve (fun _ => none, false),
      ENNReal.tsum_mul_right, (PMF.uniformOfFintype Digest).tsum_coe, one_mul]
  have hgoal : _ ≤ ENNReal.ofReal ((t : ℝ) / (N : ℝ)) :=
    heq.trans_le ((plantedPoint_dummy_avg_hit_ennreal_le eve t ht).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]))
  ennreal_to_real using hgoal

/-- **Planted-Point ROR Distinguishing Bound** (via `ProbOracleComp.IdenticalUntilBad`):
given challenge key `kChallenge : Digest`, any adaptive `t`-query distinguisher
`eve : Digest → ProbOracleComp (ROSpec (Fin N) Digest) Bool` distinguishes the planted-point real
oracle (`kChallenge = kStar`) from an independent uniform challenge (`kChallenge = kRand`) against
the pure lazy random oracle with advantage at most `t / N`. -/
theorem plantedPoint_ror_distinguish_le {N : ℕ} {Digest : Type}
    [Fintype Digest] [Nonempty Digest] [NeZero N]
    (eve : Digest → ProbOracleComp (ROSpec (Fin N) Digest) Bool) (t : ℕ)
    (ht : ∀ k, (eve k).IsQueryBounded t) :
    |(((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
        (PMF.uniformOfFintype Digest).bind fun kStar =>
          (ProbOracleComp.runWith (plantedPointRealHandler iStar kStar) (eve kStar)
            (fun _ => none, false)).map Prod.fst) true).toReal -
      (((PMF.uniformOfFintype (Fin N)).bind fun iStar =>
        (PMF.uniformOfFintype Digest).bind fun kRand =>
          (ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eve kRand)
            (fun _ => none, false)).map Prod.fst) true).toReal| ≤
      (t : ℝ) / (N : ℝ) := by
  let uI := PMF.uniformOfFintype (Fin N)
  let uK := PMF.uniformOfFintype Digest
  let μ := uI.bind fun iStar => uK.bind fun kStar =>
    (ProbOracleComp.runWith (plantedPointRealHandler iStar kStar) (eve kStar)
      (fun _ => none, false)).map Prod.fst
  let ν := uI.bind fun iStar => uK.bind fun kRand =>
    (ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eve kRand)
      (fun _ => none, false)).map Prod.fst
  have hclose : CloseTo μ ν (ENNReal.ofReal ((t : ℝ) / (N : ℝ))) := fun E => by
    have hpt (iStar : Fin N) (k : Digest) :
        ((ProbOracleComp.runWith (plantedPointRealHandler iStar k) (eve k)
            (fun _ => none, false)).map Prod.fst).toOuterMeasure E ≤
          ((ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eve k)
            (fun _ => none, false)).map Prod.fst).toOuterMeasure E +
          (ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eve k)
            (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} := by
      rw [← (plantedPoint_identicalUntilBad iStar k).bad_eq (eve k) (fun _ => none, false)]
      exact ((plantedPoint_identicalUntilBad iStar k).closeTo_run (eve k) _).map Prod.fst E
    calc μ.toOuterMeasure E
        = ∑' iStar, uI iStar * ∑' k, uK k *
            ((ProbOracleComp.runWith (plantedPointRealHandler iStar k) (eve k)
              (fun _ => none, false)).map Prod.fst).toOuterMeasure E := by
          simp only [μ, PMF.toOuterMeasure_bind_apply]
      _ ≤ ∑' iStar, uI iStar * ∑' k, uK k *
            (((ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eve k)
              (fun _ => none, false)).map Prod.fst).toOuterMeasure E +
              (ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eve k)
                (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2}) :=
          tsum_le_tsum fun iStar => mul_le_mul_of_nonneg_left (tsum_le_tsum fun k =>
            mul_le_mul_of_nonneg_left (hpt iStar k) zero_le) zero_le
      _ = ν.toOuterMeasure E + ∑' k, uK k *
            (uI.bind fun iStar => ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eve k)
              (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} := by
          simp only [mul_add, tsum_add]
          dsimp only [ν]
          simp only [PMF.toOuterMeasure_bind_apply]
          congr 1
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          exact tsum_congr fun k => tsum_congr fun b => mul_left_comm (uI b) (uK k) _
      _ ≤ ν.toOuterMeasure E + ∑' k, uK k * ((t : ℝ≥0∞) / (N : ℝ≥0∞)) := by
          gcongr
          exact plantedPoint_dummy_avg_hit_ennreal_le (eve _) t (ht _)
      _ = ν.toOuterMeasure E + ENNReal.ofReal ((t : ℝ) / (N : ℝ)) := by
          rw [ENNReal.tsum_mul_right, uK.tsum_coe, one_mul,
            ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (NeZero.pos N)),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  simpa only [PMF.toOuterMeasure_apply_singleton] using
    hclose.abs_toReal_sub_le (by positivity) {true}

/-! ### Concrete Non-Vacuity and Positive-Advantage Witness (`N = 16, q = 4, t = 1`) -/

private def eveQueryZero (k : Bool) : ProbOracleComp (ROSpec (Fin 16) Bool) Bool :=
  ProbOracleComp.query (0 : Fin 16) >>= fun d => pure (decide (d = k))

private example :
    birthdaySubsetHitProb 16 4 (by omega) = 175 / 256 ∧
      birthdaySubsetHitProb 16 4 (by omega) ≥ 1 / 2 ∧
      (∀ k, (eveQueryZero k).IsQueryBounded 1) ∧
      (((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
        (PMF.uniformOfFintype Bool).bind fun kStar =>
          ProbOracleComp.runWith (plantedPointRealHandler iStar kStar) (eveQueryZero true)
            (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2}).toReal ≤
        1 / 16 ∧
      |(((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
          (PMF.uniformOfFintype Bool).bind fun kStar =>
            (ProbOracleComp.runWith (plantedPointRealHandler iStar kStar) (eveQueryZero kStar)
              (fun _ => none, false)).map Prod.fst) true).toReal -
        (((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
          (PMF.uniformOfFintype Bool).bind fun kRand =>
            (ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eveQueryZero kRand)
              (fun _ => none, false)).map Prod.fst) true).toReal| =
        1 / 32 := by
  have heq : birthdaySubsetHitProb 16 4 (by omega) = 175 / 256 := by
    rw [birthdaySubsetHitProb_eq]; norm_num
  have hbd : ∀ k, (eveQueryZero k).IsQueryBounded 1 := fun k => by
    simpa [eveQueryZero] using
      (ProbOracleComp.IsQueryBounded.query (spec := ROSpec (Fin 16) Bool) 0).bind fun d =>
        OracleComp.IsCostBounded.pure (decide (d = k)) 0
  have hhit : (((PMF.uniformOfFintype (Fin 16)).bind fun iStar =>
      (PMF.uniformOfFintype Bool).bind fun kStar =>
        ProbOracleComp.runWith (plantedPointRealHandler iStar kStar) (eveQueryZero true)
          (fun _ => none, false)).toOuterMeasure {x | OracleComp.FlagBad x.2}).toReal ≤ 1 / 16 := by
    simpa using plantedPoint_hit_le (N := 16) (Digest := Bool) (eveQueryZero true) 1 (hbd true)
  have hmap_none (k : Bool) :
      ((Cslib.RandomOracle.answer (Function.const (Fin 16) (PMF.uniformOfFintype Bool)) 0
          (fun _ => none)).bind fun x => PMF.pure (decide (x.1 = k))) true = (2 : ℝ≥0∞)⁻¹ := by
    rw [Cslib.RandomOracle.answer_of_none _ _ _ rfl, PMF.bind_map]
    simp only [Function.comp_def, PMF.bind_apply, tsum_fintype, PMF.pure_apply]
    cases k <;> simp
  have hreal_i (iStar : Fin 16) (k : Bool) :
      ((ProbOracleComp.runWith (plantedPointRealHandler iStar k) (eveQueryZero k)
          (fun _ => none, false)).map Prod.fst) true =
        if iStar = 0 then 1 else (2 : ℝ≥0∞)⁻¹ := by
    simp only [eveQueryZero, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, plantedPointRealHandler, OracleComp.withBadFlag_false,
      PMF.map_bind, PMF.pure_map]
    by_cases h0 : iStar = 0
    · simp [h0]
    · simp only [h0, show (0 : Fin 16) ≠ iStar from Ne.symm h0, ↓reduceIte,
        PMF.bind_map, Function.comp_def]
      exact hmap_none k
  have hid_i (iStar : Fin 16) (k : Bool) :
      ((ProbOracleComp.runWith (plantedPointDummyHandler iStar) (eveQueryZero k)
          (fun _ => none, false)).map Prod.fst) true = (2 : ℝ≥0∞)⁻¹ := by
    simp only [eveQueryZero, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, plantedPointDummyHandler, OracleComp.withBadFlag_false,
      PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
    exact hmap_none k
  refine ⟨heq, birthdaySubsetHitProb_ge_half (by omega) (by omega), hbd, hhit, ?_⟩
  simp only [PMF.bind_apply, tsum_fintype, hreal_i, hid_i, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_bool, Fintype.sum_bool, Nat.cast_ofNat]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 16))]
  have her : (∑ x ∈ Finset.univ.erase (0 : Fin 16),
      (16 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹ * if x = 0 then (1 : ℝ≥0∞) else 2⁻¹) +
        (2 : ℝ≥0∞)⁻¹ * if x = 0 then (1 : ℝ≥0∞) else 2⁻¹)) =
      (15 : ℝ≥0∞) * ((16 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹ * 2⁻¹) + ((2 : ℝ≥0∞)⁻¹ * 2⁻¹))) := by
    refine (Finset.sum_congr rfl (g := fun _ =>
      (16 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹ * 2⁻¹) + ((2 : ℝ≥0∞)⁻¹ * 2⁻¹))) fun x hx => by
      simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]).trans ?_
    simp
  have hid_sum : (∑ _ : Fin 16,
      ((16 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹))) =
      (16 : ℝ≥0∞) *
        ((16 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹)) := by
    simp
  rw [her, hid_sum]
  simp only [↓reduceIte, mul_one]
  ennreal_to_real
  norm_num

end Cslib.Crypto.KeyExchange.RandomOracle
