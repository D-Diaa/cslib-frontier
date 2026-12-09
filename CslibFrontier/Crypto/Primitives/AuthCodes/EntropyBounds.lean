/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TwoStage
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Crypto.Primitives.AuthCodes
public import CslibFrontier.Crypto.Primitives.UHF.PairwiseUnpredictability
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Crypto.Protocols.MAC.OneTime
import CslibFrontier.Probability.HashFamily
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Bounds for Unconditional Authentication Codes

Information-theoretic impersonation and substitution lower bounds, key-space lower bounds,
pairwise-independent and affine sharpness, and a one-time MAC unforgeability bridge for
unconditional authentication codes (`Cslib.Crypto.Primitives.AuthCodes.AuthCode`), extending the
uniform-key combinatorial bounds in `CslibFrontier.Crypto.Primitives.AuthCodes` to **arbitrary**
source priors `pS : PMF S` and **arbitrary** key distributions `pK : PMF K`.

Following Simmons [Simmons1985], [Simmons1988] and Stinson [Stinson1990], under an independent
source distribution `pS : PMF S` and key distribution `pK : PMF K`, the induced message-key joint
law `authMsgKeyPMF c pS pK : PMF (M × K)` has key entropy `H(K)`, conditional key equivocation
`H(K | M)`, and message-key mutual information `I(M; K) = H(K) - H(K | M)` (in bits, via
`Cslib.Probability.PMF`). Every non-splitting code satisfies:
- Impersonation bound: `2 ^ (-I(M; K)) ≤ P_I` (and combinatorially `|S| / |M| ≤ P_I`).
- Substitution bound (when `2 ≤ |S|`): `2 ^ (-H(K | M)) ≤ P_S`.
- Product & key-space bounds: `|K|⁻¹ ≤ 2 ^ (-H(K)) ≤ P_I * P_S` and `(√|K|)⁻¹ ≤ max P_I P_S`.

Any Cartesian code whose tag function is pairwise independent (`IsPairwiseIndependentHash`) attains
`P_I = P_S = |T|⁻¹` for every source prior `pS`; in particular `affineAuthCode F` over any finite
field `F` attains exact sharpness in all entropy, deception, and square-root key-space bounds
(`P_I = P_S = |F|⁻¹ = (√|F × F|)⁻¹`, `H(K) = 2 log₂ |F|`, `H(K | M) = I(M; K) = log₂ |F|`)
[WegmanCarter1981], [Stinson1990], and yields a `|F|⁻¹`-unforgeable one-time MAC in
`Cslib.Crypto.oneTimeForgeExperiment` and `Cslib.Crypto.forgeExperiment`.

## Scope

This module is a standalone formalization complementing `CslibFrontier.Crypto.Primitives.AuthCodes`;
no primary-source PDFs of Simmons (1985, 1988) or Stinson (1990) were inspected locally, so no
numbered internal theorems, sections, or `register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Primitives.AuthCodes.authMsgKeyPMF`: joint distribution of `(c.encode k s, k)` for
  arbitrary `pS : PMF S` and `pK : PMF K`.
* `Cslib.Crypto.Primitives.AuthCodes.impersonationProb`: impersonation deception probability
  `P_I = max_{m ∈ M} Pr_{k ~ pK}[c.valid k m]`.
* `Cslib.Crypto.Primitives.AuthCodes.substitutionProb`: substitution deception probability
  `P_S = ∑ m, max_{m' ≠ m} Pr[M = m ∧ c.valid K m']` for `2 ≤ |S|`.

## Main results

* `Cslib.Crypto.Primitives.AuthCodes.impersonationProb_ge_card_div`: combinatorial lower bound
  `|S| / |M| ≤ impersonationProb c pK` for arbitrary key distributions `pK`.
* `Cslib.Crypto.Primitives.AuthCodes.simmons_impersonation_logb_bound`,
  `Cslib.Crypto.Primitives.AuthCodes.simmons_impersonation_bound`: Simmons' impersonation bound
  `-I(M; K) ≤ log₂ P_I` and `2 ^ (-I(M; K)) ≤ P_I` for arbitrary `pS` and `pK`.
* `Cslib.Crypto.Primitives.AuthCodes.simmons_substitution_logb_bound`,
  `Cslib.Crypto.Primitives.AuthCodes.simmons_substitution_bound`: Simmons' substitution bound
  `-H(K | M) ≤ log₂ P_S` and `2 ^ (-H(K | M)) ≤ P_S` whenever `2 ≤ |S|`.
* `Cslib.Crypto.Primitives.AuthCodes.simmons_product_bound`,
  `Cslib.Crypto.Primitives.AuthCodes.stinson_keyCard_product_lower_bound`,
  `Cslib.Crypto.Primitives.AuthCodes.stinson_keyCard_lower_bound`:
  `|K|⁻¹ ≤ 2 ^ (-H(K)) ≤ P_I * P_S` and `(√|K|)⁻¹ ≤ max P_I P_S`.
* `Cslib.Crypto.Primitives.AuthCodes.impersonationProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.substitutionProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_impersonationProb`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_substitutionProb`,
  `Cslib.Crypto.Primitives.AuthCodes.stronglyUniversal_authCode_tight`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_entropies`: exact `|T|⁻¹` deception
  probabilities for pairwise-independent Cartesian codes and full entropy/key-space sharpness of
  `affineAuthCode F` for arbitrary source priors `pS`.
* `Cslib.Crypto.Primitives.AuthCodes.isPairwiseUnpredictable_affineAuthCode`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_oneTimeForge_le`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_forgeExperiment_freshPair_le`: bridge from
  `affineAuthCode F` to `|F|⁻¹` one-time MAC unforgeability in `Cslib.Crypto`.

## References

* [G. J. Simmons, *Authentication Theory/Coding Theory*][Simmons1985]
* [G. J. Simmons, *A Survey of Information Authentication*][Simmons1988]
* [D. R. Stinson, *The Combinatorics of Authentication and Secrecy Codes*][Stinson1990]
* [M. N. Wegman, J. L. Carter, *New Hash Functions and Their Use in Authentication and Set
  Equality*][WegmanCarter1981]
-/

public section

namespace Cslib.Crypto.Primitives.AuthCodes

open scoped BigOperators ENNReal
open Cslib.Probability

variable {S M T K : Type*}

/-! ### 1. Joint Message-Key Law and Deception Probabilities -/

/-- Joint distribution of `(message, key)` induced by drawing a source state `s ~ pS` and an
independent key `k ~ pK` and emitting `(c.encode k s, k)`. -/
@[expose] noncomputable def authMsgKeyPMF (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    PMF (M × K) :=
  pS.bind fun s => pK.map fun k => (c.encode k s, k)

/-- The key marginal of `authMsgKeyPMF c pS pK` is `pK`. -/
@[simp] theorem authMsgKeyPMF_map_snd (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (authMsgKeyPMF c pS pK).map Prod.snd = pK := by
  simp only [authMsgKeyPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id pK

/-- Pointwise real probability mass of `(m, k)` under `authMsgKeyPMF c pS pK`. -/
theorem authMsgKeyPMF_apply_toReal [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (m : M) (k : K) :
    (authMsgKeyPMF c pS pK (m, k)).toReal =
      ∑ s : S, if c.encode k s = m then (pS s).toReal * (pK k).toReal else 0 := by
  classical
  have henn : authMsgKeyPMF c pS pK (m, k) =
      ∑ s : S, if c.encode k s = m then pS s * pK k else 0 := by
    rw [authMsgKeyPMF, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [PMF.map_apply, tsum_eq_single k fun k' hk' => by simp [Prod.mk.injEq, Ne.symm hk']]
    simp only [Prod.mk.injEq, and_true, eq_comm (a := m)]
    split_ifs <;> simp
  rw [henn, ENNReal.toReal_sum fun s _ => by
    split_ifs
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [ENNReal.toReal_mul]

/-- Any `(m, k)` with nonzero probability under `authMsgKeyPMF` satisfies `c.valid k m`. -/
theorem valid_of_authMsgKeyPMF_ne_zero (c : AuthCode S M K) (pS : PMF S) (pK : PMF K)
    {m : M} {k : K} (hne : authMsgKeyPMF c pS pK (m, k) ≠ 0) : c.valid k m := by
  have hsupp : (m, k) ∈ (authMsgKeyPMF c pS pK).support := (PMF.mem_support_iff _ _).mpr hne
  rw [authMsgKeyPMF, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨s, _, hs⟩ := hsupp
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨k', _, hk'⟩ := hs
  obtain ⟨hm, rfl⟩ := Prod.mk.inj hk'
  exact ⟨s, hm⟩

/-- A non-splitting code with at least two source states and a key has at least two messages, so
`Finset.univ.erase m` is nonempty for every `m : M`. -/
theorem univ_erase_nonempty [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (hS : 2 ≤ Fintype.card S) (hK : Nonempty K) (m : M) :
    (Finset.univ.erase m).Nonempty := by
  obtain ⟨k⟩ := hK
  have hle : Fintype.card S ≤ Fintype.card M :=
    Fintype.card_le_of_injective _ (c.encode_injective k)
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ]
  omega

/-- Impersonation deception probability `P_I = max_{m ∈ M} Pr_{k ~ pK}[c.valid k m]` for an
authentication code `c` under an arbitrary key distribution `pK`. -/
@[expose] noncomputable def impersonationProb [Fintype M] [Nonempty M]
    (c : AuthCode S M K) (pK : PMF K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : M =>
    (pK.toOuterMeasure {k | c.valid k m}).toReal

/-- Finite-sum form of `impersonationProb` on a finite key space. -/
theorem impersonationProb_eq_sum [Fintype M] [Nonempty M] [Fintype K]
    (c : AuthCode S M K) (pK : PMF K) :
    impersonationProb c pK =
      open Classical in
      Finset.univ.sup' Finset.univ_nonempty fun m : M =>
        ∑ k : K, if c.valid k m then (pK k).toReal else 0 := by
  classical
  simp only [impersonationProb, PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]

/-- `impersonationProb` is nonnegative. -/
theorem impersonationProb_nonneg [Fintype M] [Nonempty M] (c : AuthCode S M K) (pK : PMF K) :
    0 ≤ impersonationProb c pK := by
  obtain ⟨m, hm⟩ := (Finset.univ_nonempty : (Finset.univ : Finset M).Nonempty)
  exact le_trans ENNReal.toReal_nonneg
    (Finset.le_sup' (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal) hm)

/-- `impersonationProb` is strictly positive whenever the source space `S` is nonempty. -/
theorem impersonationProb_pos [Nonempty S] [Fintype M] [Nonempty M]
    (c : AuthCode S M K) (pK : PMF K) : 0 < impersonationProb c pK := by
  obtain ⟨k₀, hk₀⟩ := pK.support_nonempty
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hpos : 0 < (pK.toOuterMeasure {k | c.valid k (c.encode k₀ s₀)}).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff pK _).mpr ⟨k₀, ⟨s₀, rfl⟩, hk₀⟩
  exact lt_of_lt_of_le hpos (Finset.le_sup'
    (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal) (Finset.mem_univ _))

/-- `impersonationProb` never exceeds `1`. -/
theorem impersonationProb_le_one [Fintype M] [Nonempty M] (c : AuthCode S M K) (pK : PMF K) :
    impersonationProb c pK ≤ 1 :=
  Finset.sup'_le _ _ fun _ _ => PMF.toOuterMeasure_toReal_le_one pK _

/-- Combinatorial impersonation lower bound for arbitrary key distributions `pK`:
`|S| / |M| ≤ impersonationProb c pK`. -/
theorem impersonationProb_ge_card_div [Fintype S] [Fintype M] [Nonempty M] [Finite K]
    (c : AuthCode S M K) (pK : PMF K) :
    (Fintype.card S : ℝ) / (Fintype.card M : ℝ) ≤ impersonationProb c pK := by
  classical
  let := Fintype.ofFinite K
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ m : M, (pK.toOuterMeasure {k | c.valid k m}).toReal = (Fintype.card S : ℝ) := by
    simp only [PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
    trans ∑ k : K, (pK k).toReal * (Fintype.card S : ℝ)
    · refine Finset.sum_congr rfl fun k _ => ?_
      have himg :
          Finset.univ.filter (fun m : M => c.valid k m) = Finset.univ.image (c.encode k) := by
        ext m
        rw [Finset.mem_filter, Finset.mem_image]
        exact ⟨fun ⟨_, s, hs⟩ => ⟨s, Finset.mem_univ s, hs⟩,
          fun ⟨s, _, hs⟩ => ⟨Finset.mem_univ m, s, hs⟩⟩
      trans ∑ _x ∈ Finset.univ.filter (fun m : M => c.valid k m), (pK k).toReal
      · rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun m _ => by by_cases h : c.valid k m <;> simp [h]
      · rw [himg, Finset.sum_const,
          Finset.card_image_of_injective Finset.univ (c.encode_injective k), Finset.card_univ,
          nsmul_eq_mul, mul_comm]
    · rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hle : (Fintype.card S : ℝ) ≤ (Fintype.card M : ℝ) * impersonationProb c pK := by
    calc (Fintype.card S : ℝ)
        = ∑ m : M, (pK.toOuterMeasure {k | c.valid k m}).toReal := hsum.symm
      _ ≤ ∑ _m : M, impersonationProb c pK := Finset.sum_le_sum fun m _ =>
          Finset.le_sup' (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal)
            (Finset.mem_univ m)
      _ = (Fintype.card M : ℝ) * impersonationProb c pK := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (div_le_iff₀ hM_pos).mpr (by simpa [mul_comm] using hle)

/-- Optimal substitution deception probability
`P_S = ∑ m, max_{m' ≠ m} Pr[M = m ∧ c.valid K m']` for an authentication code `c` under arbitrary
source distribution `pS` and key distribution `pK` (with `2 ≤ |S|`). -/
@[expose] noncomputable def substitutionProb [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) : ℝ :=
  ∑ m : M,
    (Finset.univ.erase m).sup' (univ_erase_nonempty c hS pK.support_nonempty.nonempty m)
      fun m' => ((authMsgKeyPMF c pS pK).toOuterMeasure
        {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal

private noncomputable def substMsgProb [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) (m : M) : ℝ :=
  (Finset.univ.erase m).sup' (univ_erase_nonempty c hS pK.support_nonempty.nonempty m)
    fun m' => ((authMsgKeyPMF c pS pK).toOuterMeasure
      {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal

/-- Explicit finite-sum form of `substitutionProb` matching the double sum over keys and source
states. -/
theorem substitutionProb_eq_sum [Fintype S] [Fintype M] [DecidableEq M] [Fintype K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    substitutionProb c pS pK hS =
      open Classical in
      ∑ m : M,
        (Finset.univ.erase m).sup' (univ_erase_nonempty c hS pK.support_nonempty.nonempty m)
          fun m' => ∑ k : K, ∑ s : S,
            if c.encode k s = m ∧ c.valid k m' then (pS s).toReal * (pK k).toReal else 0 := by
  classical
  refine Finset.sum_congr rfl fun m _ => Finset.sup'_congr _ rfl fun m' _ => ?_
  rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq, ite_and]
  rw [Finset.sum_eq_single m (fun m₁ _ hm₁ => by simp [hm₁])
    (fun h => (h (Finset.mem_univ m)).elim)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hv : c.valid k m'
  · simp [hv, authMsgKeyPMF_apply_toReal]
  · simp [hv]

private theorem substMsgProb_nonneg [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) (m : M) :
    0 ≤ substMsgProb c pS pK hS m := by
  obtain ⟨m', hm'⟩ := univ_erase_nonempty c hS pK.support_nonempty.nonempty m
  exact le_trans ENNReal.toReal_nonneg
    (Finset.le_sup' (f := fun m' : M => ((authMsgKeyPMF c pS pK).toOuterMeasure
      {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal) hm')

private theorem authMsgKeyPMF_le_substMsgProb [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) (m : M) (k : K) :
    (authMsgKeyPMF c pS pK (m, k)).toReal ≤ substMsgProb c pS pK hS m := by
  classical
  by_cases hmk : authMsgKeyPMF c pS pK (m, k) = 0
  · rw [hmk, ENNReal.toReal_zero]
    exact substMsgProb_nonneg c pS pK hS m
  · obtain ⟨s, hs⟩ := valid_of_authMsgKeyPMF_ne_zero c pS pK hmk
    have herase : (Finset.univ.erase s).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
      omega
    obtain ⟨s', hs'⟩ := herase
    have hm'_ne : c.encode k s' ≠ m := fun heq =>
      (Finset.mem_erase.mp hs').1 (c.encode_injective k (heq.trans hs.symm))
    have hsub : ({(m, k)} : Set (M × K)) ⊆ {pair | pair.1 = m ∧ c.valid pair.2 (c.encode k s')} :=
      fun _ hp => by rcases Set.mem_singleton_iff.mp hp with rfl; exact ⟨rfl, s', rfl⟩
    have hmono := PMF.toOuterMeasure_toReal_mono (authMsgKeyPMF c pS pK) hsub
    rw [PMF.toOuterMeasure_apply_singleton] at hmono
    exact hmono.trans (Finset.le_sup' (f := fun m' : M => ((authMsgKeyPMF c pS pK).toOuterMeasure
      {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal)
      (Finset.mem_erase.mpr ⟨hm'_ne, Finset.mem_univ _⟩))

/-- `substitutionProb` is nonnegative. -/
theorem substitutionProb_nonneg [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    0 ≤ substitutionProb c pS pK hS :=
  Finset.sum_nonneg fun m _ => substMsgProb_nonneg c pS pK hS m

/-- `substitutionProb` is strictly positive whenever `2 ≤ |S|`. -/
theorem substitutionProb_pos [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    0 < substitutionProb c pS pK hS := by
  obtain ⟨⟨m₀, k₀⟩, hmk₀⟩ := (authMsgKeyPMF c pS pK).support_nonempty
  have hpos : 0 < (authMsgKeyPMF c pS pK (m₀, k₀)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmk₀) (PMF.apply_ne_top _ _)
  have hle := authMsgKeyPMF_le_substMsgProb c pS pK hS m₀ k₀
  have hsum : substMsgProb c pS pK hS m₀ ≤ substitutionProb c pS pK hS :=
    Finset.single_le_sum (f := substMsgProb c pS pK hS)
      (fun m _ => substMsgProb_nonneg c pS pK hS m) (Finset.mem_univ m₀)
  exact lt_of_lt_of_le hpos (hle.trans hsum)

/-- `substitutionProb` never exceeds `1`. -/
theorem substitutionProb_le_one [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    substitutionProb c pS pK hS ≤ 1 := by
  set ρ := authMsgKeyPMF c pS pK
  have hle : ∀ m : M, substMsgProb c pS pK hS m ≤ ((ρ.map Prod.fst) m).toReal := fun m =>
    Finset.sup'_le _ _ fun m' _ => by
      have hsub : {pair : M × K | pair.1 = m ∧ c.valid pair.2 m'} ⊆ Prod.fst ⁻¹' {m} :=
        fun _ hp => hp.1
      simpa only [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton] using
        PMF.toOuterMeasure_toReal_mono ρ hsub
  calc substitutionProb c pS pK hS
      = ∑ m : M, substMsgProb c pS pK hS m := rfl
    _ ≤ ∑ m : M, ((ρ.map Prod.fst) m).toReal := Finset.sum_le_sum fun m _ => hle m
    _ = 1 := PMF.sum_toReal (ρ.map Prod.fst)

/-! ### 2. Simmons' Information-Theoretic Impersonation and Substitution Bounds -/

/-- Weighted Jensen inequality for `Real.log` via `log x ≤ x - 1`: if `w i ≥ 0`, `∑ w i = 1`,
`f i > 0` on `{i | w i ≠ 0}`, `A > 0`, and `∑ w i * f i ≤ A`, then `∑ w i * log (f i) ≤ log A`. -/
private theorem sum_mul_log_le_log_of_sum_mul_le {ι : Type*} (s : Finset ι)
    (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hf : ∀ i ∈ s, w i ≠ 0 → 0 < f i) {A : ℝ} (hA : 0 < A)
    (hle : ∑ i ∈ s, w i * f i ≤ A) :
    ∑ i ∈ s, w i * Real.log (f i) ≤ Real.log A := by
  have hpoint : ∀ i ∈ s, w i * (Real.log (f i) - Real.log A) ≤ w i * (f i / A - 1) := by
    intro i hi
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hfi : 0 < f i := hf i hi hwi
      rw [← Real.log_div hfi.ne' hA.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hfi hA)) (hw i hi)
  have htot := Finset.sum_le_sum hpoint
  have hlhs : ∑ i ∈ s, w i * (Real.log (f i) - Real.log A) =
      (∑ i ∈ s, w i * Real.log (f i)) - Real.log A := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  have hrhs : ∑ i ∈ s, w i * (f i / A - 1) = (∑ i ∈ s, w i * f i) / A - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum]
    congr 1
    simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [hlhs, hrhs] at htot
  have hdiv : (∑ i ∈ s, w i * f i) / A ≤ 1 := (div_le_one hA).mpr hle
  linarith

private theorem neg_mutualInfo_mul_log_two {α β : Type*} [Fintype α] [Fintype β]
    (joint : PMF (α × β)) :
    -PMF.mutualInfo joint * Real.log 2 =
      ∑ z : α × β,
        (joint z).toReal *
          Real.log ((((joint.map Prod.fst) z.1).toReal * ((joint.map Prod.snd) z.2).toReal) /
            (joint z).toReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, PMF.conditionalEntropy,
    PMF.entropy_eq_sum, PMF.entropy_eq_sum, PMF.entropy_eq_sum]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_div, neg_sub, sub_neg_eq_add,
    add_mul, div_mul_cancel₀ _ hlog2]
  rw [PMF.sum_map_mul joint Prod.fst (fun a => Real.log ((joint.map Prod.fst) a).toReal),
    PMF.sum_map_mul joint Prod.snd (fun b => Real.log ((joint.map Prod.snd) b).toReal),
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : joint z = 0
  · simp [hz]
  · have h1 := ENNReal.toReal_pos
      ((PMF.mem_support_map_iff Prod.fst joint z.1).mpr ⟨z, hz, rfl⟩) (PMF.apply_ne_top _ _)
    have h2 := ENNReal.toReal_pos
      ((PMF.mem_support_map_iff Prod.snd joint z.2).mpr ⟨z, hz, rfl⟩) (PMF.apply_ne_top _ _)
    rw [Real.log_div (mul_pos h1 h2).ne' (ENNReal.toReal_pos hz (PMF.apply_ne_top _ _)).ne',
      Real.log_mul h1.ne' h2.ne']
    ring

private theorem neg_conditionalEntropy_mul_log_two {α β : Type*} [Fintype α] [Fintype β]
    (joint : PMF (α × β)) :
    -PMF.conditionalEntropy joint * Real.log 2 =
      ∑ a : α, ∑ b : β,
        (joint (a, b)).toReal *
          Real.log ((joint (a, b)).toReal / ((joint.map Prod.fst) a).toReal) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [PMF.conditionalEntropy_eq_sum_surprisal, Fintype.sum_prod_type, neg_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : joint (a, b) = 0
  · simp [hab]
  · have ha : a ∈ (joint.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨(a, b), (PMF.mem_support_iff _ _).mpr hab, rfl⟩
    rw [PMF.surprisal, PMF.conditionalSnd_apply joint a ha b, ENNReal.toReal_div, Real.logb]
    field_simp [hlog2]

/-- **Simmons' impersonation lower bound** (logarithmic form): for any authentication code and
arbitrary source and key distributions `pS` and `pK`, `-I(M; K) ≤ log₂ P_I`. -/
theorem simmons_impersonation_logb_bound [Fintype M] [Nonempty M] [Finite K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    -PMF.mutualInfo (authMsgKeyPMF c pS pK) ≤ Real.logb 2 (impersonationProb c pK) := by
  classical
  let := Fintype.ofFinite K
  have : Nonempty S := pS.support_nonempty.nonempty
  set ρ := authMsgKeyPMF c pS pK
  set pM := ρ.map Prod.fst
  have hsum_le :
      ∑ z : M × K, (ρ z).toReal * (((pM z.1).toReal * (pK z.2).toReal) / (ρ z).toReal) ≤
        impersonationProb c pK := by
    rw [Fintype.sum_prod_type]
    calc ∑ m : M, ∑ k : K, (ρ (m, k)).toReal *
            (((pM m).toReal * (pK k).toReal) / (ρ (m, k)).toReal)
        ≤ ∑ m : M, ∑ k : K, if c.valid k m then (pM m).toReal * (pK k).toReal else 0 := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => ?_
          by_cases hmk : (ρ (m, k)).toReal = 0
          · rw [hmk, zero_mul]
            split_ifs <;> positivity
          · have hne : ρ (m, k) ≠ 0 := fun h0 => hmk (by simp [h0])
            rw [ite_eq_left (valid_of_authMsgKeyPMF_ne_zero c pS pK hne), mul_div_cancel₀ _ hmk]
      _ = ∑ m : M, (pM m).toReal * (pK.toOuterMeasure {k | c.valid k m}).toReal := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp [Set.mem_ofPred_eq]
      _ ≤ ∑ m : M, (pM m).toReal * impersonationProb c pK :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal)
              (Finset.mem_univ m)) ENNReal.toReal_nonneg
      _ = impersonationProb c pK := by rw [← Finset.sum_mul, PMF.sum_toReal pM, one_mul]
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)), neg_mutualInfo_mul_log_two,
    authMsgKeyPMF_map_snd]
  refine sum_mul_log_le_log_of_sum_mul_le Finset.univ (fun z => (ρ z).toReal)
    (fun z => ((pM z.1).toReal * (pK z.2).toReal) / (ρ z).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (PMF.sum_toReal ρ) (fun ⟨m, k⟩ _ hmk => ?_)
    (impersonationProb_pos c pK) hsum_le
  have hne : ρ (m, k) ≠ 0 := fun h0 => hmk (by simp [h0])
  have hmk_pos : 0 < (ρ (m, k)).toReal := ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
  have hm_pos : 0 < (pM m).toReal := ENNReal.toReal_pos
    ((PMF.mem_support_map_iff Prod.fst ρ m).mpr ⟨(m, k), hne, rfl⟩) (PMF.apply_ne_top _ _)
  have hk_pos : 0 < (pK k).toReal := ENNReal.toReal_pos
    (authMsgKeyPMF_map_snd c pS pK ▸
      (PMF.mem_support_map_iff Prod.snd ρ k).mpr ⟨(m, k), hne, rfl⟩) (PMF.apply_ne_top _ _)
  exact div_pos (mul_pos hm_pos hk_pos) hmk_pos

/-- **Simmons' impersonation lower bound** (exponential form):
`2 ^ (-I(M; K)) ≤ impersonationProb c pK` for arbitrary `pS` and `pK`. -/
theorem simmons_impersonation_bound [Fintype M] [Nonempty M] [Finite K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (2 : ℝ) ^ (-PMF.mutualInfo (authMsgKeyPMF c pS pK)) ≤ impersonationProb c pK := by
  have : Nonempty S := pS.support_nonempty.nonempty
  calc (2 : ℝ) ^ (-PMF.mutualInfo (authMsgKeyPMF c pS pK))
      ≤ (2 : ℝ) ^ (Real.logb 2 (impersonationProb c pK)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (simmons_impersonation_logb_bound c pS pK)
    _ = impersonationProb c pK := Real.rpow_logb (by norm_num) (by norm_num)
        (impersonationProb_pos c pK)

/-- **Simmons' substitution lower bound** (logarithmic form): whenever `2 ≤ |S|`,
`-H(K | M) ≤ log₂ P_S` for arbitrary source and key distributions `pS` and `pK`. -/
theorem simmons_substitution_logb_bound [Fintype S] [Fintype M] [DecidableEq M] [Finite K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    -PMF.conditionalEntropy (authMsgKeyPMF c pS pK) ≤
      Real.logb 2 (substitutionProb c pS pK hS) := by
  let := Fintype.ofFinite K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPS_pos : 0 < substitutionProb c pS pK hS := substitutionProb_pos c pS pK hS
  set ρ := authMsgKeyPMF c pS pK
  set pM := ρ.map Prod.fst
  have hpM_row : ∀ m : M, (pM m).toReal = ∑ k : K, (ρ (m, k)).toReal := fun m => by
    rw [PMF.map_fst_apply, tsum_fintype, ENNReal.toReal_sum fun k _ => PMF.apply_ne_top _ _]
  have hstep1 : -PMF.conditionalEntropy ρ * Real.log 2 ≤
      ∑ m : M, (pM m).toReal * Real.log (substMsgProb c pS pK hS m / (pM m).toReal) := by
    rw [neg_conditionalEntropy_mul_log_two]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [show (pM m).toReal * Real.log (substMsgProb c pS pK hS m / (pM m).toReal) =
        ∑ k : K, (ρ (m, k)).toReal * Real.log (substMsgProb c pS pK hS m / (pM m).toReal) by
      rw [← Finset.sum_mul, ← hpM_row m]]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hmk : ρ (m, k) = 0
    · simp [hmk]
    · have hmk_pos : 0 < (ρ (m, k)).toReal := ENNReal.toReal_pos hmk (PMF.apply_ne_top _ _)
      have hm_pos : 0 < (pM m).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_map_iff _ _ _).mpr ⟨(m, k), hmk, rfl⟩)
          (PMF.apply_ne_top _ _)
      refine mul_le_mul_of_nonneg_left ?_ hmk_pos.le
      exact Real.log_le_log (div_pos hmk_pos hm_pos)
        (div_le_div_of_nonneg_right (authMsgKeyPMF_le_substMsgProb c pS pK hS m k) hm_pos.le)
  have hsum_le : ∑ m : M, (pM m).toReal * (substMsgProb c pS pK hS m / (pM m).toReal) ≤
      substitutionProb c pS pK hS := by
    change ∑ m : M, (pM m).toReal * (substMsgProb c pS pK hS m / (pM m).toReal) ≤
      ∑ m : M, substMsgProb c pS pK hS m
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hm : (pM m).toReal = 0
    · rw [hm, zero_mul]
      exact substMsgProb_nonneg c pS pK hS m
    · rw [mul_div_cancel₀ _ hm]
  have hstep2 : ∑ m : M, (pM m).toReal * Real.log (substMsgProb c pS pK hS m / (pM m).toReal) ≤
      Real.log (substitutionProb c pS pK hS) := by
    refine sum_mul_log_le_log_of_sum_mul_le Finset.univ (fun m => (pM m).toReal)
      (fun m => substMsgProb c pS pK hS m / (pM m).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (PMF.sum_toReal pM) (fun m _ hm => ?_)
      hPS_pos hsum_le
    have hm_pos : 0 < (pM m).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm)
    rw [hpM_row m] at hm
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hmk_pos : 0 < (ρ (m, k)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hk)
    exact div_pos (lt_of_lt_of_le hmk_pos (authMsgKeyPMF_le_substMsgProb c pS pK hS m k)) hm_pos
  rw [Real.logb, le_div_iff₀ hlog2_pos]
  exact hstep1.trans hstep2

/-- **Simmons' substitution lower bound** (exponential form): whenever `2 ≤ |S|`,
`2 ^ (-H(K | M)) ≤ substitutionProb c pS pK hS` for arbitrary `pS` and `pK`. -/
theorem simmons_substitution_bound [Fintype S] [Fintype M] [DecidableEq M] [Finite K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    (2 : ℝ) ^ (-PMF.conditionalEntropy (authMsgKeyPMF c pS pK)) ≤
      substitutionProb c pS pK hS := by
  calc (2 : ℝ) ^ (-PMF.conditionalEntropy (authMsgKeyPMF c pS pK))
      ≤ (2 : ℝ) ^ (Real.logb 2 (substitutionProb c pS pK hS)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (simmons_substitution_logb_bound c pS pK hS)
    _ = substitutionProb c pS pK hS :=
        Real.rpow_logb (by norm_num) (by norm_num) (substitutionProb_pos c pS pK hS)

/-! ### 3. Simmons' Product Bound and Stinson's Key-Space Lower Bounds -/

/-- **Simmons' product bound**: combining `simmons_impersonation_bound` and
`simmons_substitution_bound` via `H(K) = I(M; K) + H(K | M)` gives
`2 ^ (-H(K)) ≤ P_I * P_S`. -/
theorem simmons_product_bound [Fintype S] [Fintype M] [Nonempty M] [DecidableEq M] [Finite K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    (2 : ℝ) ^ (-PMF.entropy pK) ≤ impersonationProb c pK * substitutionProb c pS pK hS := by
  have hsplit : PMF.mutualInfo (authMsgKeyPMF c pS pK) =
      PMF.entropy pK - PMF.conditionalEntropy (authMsgKeyPMF c pS pK) := by
    simpa only [authMsgKeyPMF_map_snd] using
      PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (authMsgKeyPMF c pS pK)
  have hexp : -PMF.entropy pK =
      -PMF.mutualInfo (authMsgKeyPMF c pS pK) +
        -PMF.conditionalEntropy (authMsgKeyPMF c pS pK) := by linarith
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul (simmons_impersonation_bound c pS pK) (simmons_substitution_bound c pS pK hS)
    (Real.rpow_nonneg (by norm_num) _) (impersonationProb_nonneg c pK)

/-- **Stinson's product key-space lower bound**:
`|K|⁻¹ ≤ impersonationProb c pK * substitutionProb c pS pK hS` for arbitrary `pS` and `pK`. -/
theorem stinson_keyCard_product_lower_bound [Fintype S] [Fintype M] [Nonempty M] [DecidableEq M]
    [Fintype K] (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    (Fintype.card K : ℝ)⁻¹ ≤ impersonationProb c pK * substitutionProb c pS pK hS := by
  have : Nonempty K := pK.support_nonempty.nonempty
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card K : ℝ)⁻¹
      = ((2 : ℝ) ^ (Real.logb 2 (Fintype.card K)))⁻¹ := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hK_pos]
    _ = (2 : ℝ) ^ (-Real.logb 2 (Fintype.card K)) := (Real.rpow_neg (by norm_num) _).symm
    _ ≤ (2 : ℝ) ^ (-PMF.entropy pK) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (PMF.entropy_le_log_card pK))
    _ ≤ impersonationProb c pK * substitutionProb c pS pK hS :=
        simmons_product_bound c pS pK hS

/-- **Simmons–Stinson square-root key-space lower bound**:
`(√|K|)⁻¹ ≤ max (impersonationProb c pK) (substitutionProb c pS pK hS)`. -/
theorem stinson_keyCard_lower_bound [Fintype S] [Fintype M] [Nonempty M] [DecidableEq M]
    [Fintype K] (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (hS : 2 ≤ Fintype.card S) :
    (Real.sqrt (Fintype.card K : ℝ))⁻¹ ≤
      max (impersonationProb c pK) (substitutionProb c pS pK hS) := by
  set Mmax := max (impersonationProb c pK) (substitutionProb c pS pK hS)
  have hMmax_nn : 0 ≤ Mmax := le_trans (impersonationProb_nonneg c pK) (le_max_left _ _)
  have hsq : ((Real.sqrt (Fintype.card K : ℝ))⁻¹) ^ 2 ≤ Mmax ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq]
    exact (stinson_keyCard_product_lower_bound c pS pK hS).trans
      (mul_le_mul (le_max_left _ _) (le_max_right _ _)
        (substitutionProb_nonneg c pS pK hS) hMmax_nn)
  exact le_of_sq_le_sq hsq hMmax_nn

/-! ### 4. Tightness of Pairwise-Independent Cartesian Codes and `affineAuthCode F` -/

/-- Any Cartesian code with a pairwise-independent tag function attains exact impersonation
probability `|T|⁻¹` under uniform keys. -/
theorem impersonationProb_of_isPairwiseIndependentHash [Fintype S] [Nonempty S] [Fintype T]
    [Nonempty T] [DecidableEq T] [Fintype K] [Nonempty K] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) :
    impersonationProb c.toAuthCode (PMF.uniformOfFintype K) = (Fintype.card T : ℝ)⁻¹ := by
  have hmsg : ∀ m : S × T,
      ((PMF.uniformOfFintype K).toOuterMeasure {k | c.toAuthCode.valid k m}).toReal =
        (Fintype.card T : ℝ)⁻¹ := fun ⟨s, t⟩ => by
    change (impProb c.toAuthCode (s, t)).toReal = (Fintype.card T : ℝ)⁻¹
    rw [impProb_of_isPairwiseIndependentHash c hh s t, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [impersonationProb]
  simp_rw [hmsg]
  exact Finset.sup'_const _ _

private theorem authMsgKeyPMF_toOuterMeasure_cartesian (c : CartesianAuthCode S T K)
    (pS : PMF S) (pK : PMF K) (s₁ s₂ : S) (t₁ t₂ : T) :
    (authMsgKeyPMF c.toAuthCode pS pK).toOuterMeasure
        {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 (s₂, t₂)} =
      pS s₁ * pK.toOuterMeasure
        {k | c.toAuthCode.valid k (s₁, t₁) ∧ c.toAuthCode.valid k (s₂, t₂)} := by
  rw [authMsgKeyPMF, PMF.toOuterMeasure_bind_apply, tsum_eq_single s₁]
  · rw [PMF.toOuterMeasure_map_apply]
    congr 2
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, CartesianAuthCode.valid_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(Prod.mk.inj h1).2, h2⟩, fun ⟨h1, h2⟩ => ⟨Prod.ext rfl h1, h2⟩⟩
  · intro s hs
    rw [PMF.toOuterMeasure_map_apply,
      show (fun k => (c.toAuthCode.encode k s, k)) ⁻¹'
        {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 (s₂, t₂)} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun k hk => hs (Prod.mk.inj hk.1).1]
    simp

/-- Any Cartesian code with a pairwise-independent tag function attains exact substitution
probability `|T|⁻¹` under uniform keys and any source distribution `pS` (when `2 ≤ |S|`). -/
theorem substitutionProb_of_isPairwiseIndependentHash [Fintype S] [DecidableEq S] [Fintype T]
    [Nonempty T] [DecidableEq T] [Fintype K] [Nonempty K] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) (pS : PMF S) (hS : 2 ≤ Fintype.card S) :
    substitutionProb c.toAuthCode pS (PMF.uniformOfFintype K) hS = (Fintype.card T : ℝ)⁻¹ := by
  have hT_ne : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpair : ∀ (s₁ : S) (t₁ : T) (s₂ : S) (t₂ : T), (s₂, t₂) ≠ (s₁, t₁) →
      ((authMsgKeyPMF c.toAuthCode pS (PMF.uniformOfFintype K)).toOuterMeasure
        {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 (s₂, t₂)}).toReal =
        if s₁ = s₂ then 0
        else (pS s₁).toReal * ((Fintype.card T : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹) := by
    intro s₁ t₁ s₂ t₂ hne
    rw [authMsgKeyPMF_toOuterMeasure_cartesian]
    change (pS s₁ * subJointProb c.toAuthCode (s₁, t₁) (s₂, t₂)).toReal = _
    by_cases hs : s₁ = s₂
    · subst hs
      have ht : t₂ ≠ t₁ := fun h => hne (Prod.ext rfl h)
      have hempty :
          {k : K | c.toAuthCode.valid k (s₁, t₁) ∧ c.toAuthCode.valid k (s₁, t₂)} = ∅ := by
        ext k
        simp only [CartesianAuthCode.valid_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2
        exact ht (h2.symm.trans h1)
      rw [subJointProb, hempty]
      simp
    · rw [ite_eq_right hs, ← subCondProb_mul_impProb c.toAuthCode (s₁, t₁) (s₂, t₂)
        (c.consistentKeys_nonempty hh s₁ t₁),
        subCondProb_of_isPairwiseIndependentHash c hh hs t₁ t₂,
        impProb_of_isPairwiseIndependentHash c hh s₁ t₁]
      ennreal_to_real
  have hsup : ∀ m : S × T, substMsgProb c.toAuthCode pS (PMF.uniformOfFintype K) hS m =
      (pS m.1).toReal * ((Fintype.card T : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹) := fun ⟨s₁, t₁⟩ => by
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨s₂, t₂⟩ hm' => ?_) ?_
    · rw [hpair s₁ t₁ s₂ t₂ (Finset.mem_erase.mp hm').1]
      split_ifs
      · positivity
      · exact le_rfl
    · have herase : (Finset.univ.erase s₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ s₁), Finset.card_univ]
        omega
      obtain ⟨s₂, hs₂⟩ := herase
      have hsne : s₁ ≠ s₂ := (Finset.mem_erase.mp hs₂).1.symm
      have hmem : (s₂, t₁) ∈ Finset.univ.erase (s₁, t₁) :=
        Finset.mem_erase.mpr ⟨fun h => hsne (congrArg Prod.fst h).symm, Finset.mem_univ _⟩
      have hge := Finset.le_sup' (f := fun m' : S × T =>
        ((authMsgKeyPMF c.toAuthCode pS (PMF.uniformOfFintype K)).toOuterMeasure
          {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 m'}).toReal) hmem
      rwa [hpair s₁ t₁ s₂ t₁ (fun h => hsne (congrArg Prod.fst h).symm), ite_eq_right hsne] at hge
  change ∑ m : S × T, substMsgProb c.toAuthCode pS (PMF.uniformOfFintype K) hS m = _
  simp_rw [hsup, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal pS, one_mul]
  field_simp [hT_ne]

/-- Exact impersonation probability `|F|⁻¹` for `affineAuthCode F` under uniform keys. -/
theorem affineAuthCode_impersonationProb (F : Type*) [Field F] [Fintype F] :
    impersonationProb (affineAuthCode F).toAuthCode (PMF.uniformOfFintype (F × F)) =
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  exact impersonationProb_of_isPairwiseIndependentHash (affineAuthCode F)
    (isPairwiseIndependentHash_affineAuthCode F)

/-- Exact substitution probability `|F|⁻¹` for `affineAuthCode F` under uniform keys and any
source distribution `pS`. -/
theorem affineAuthCode_substitutionProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (pS : PMF F) :
    substitutionProb (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))
        Fintype.one_lt_card =
      (Fintype.card F : ℝ)⁻¹ :=
  substitutionProb_of_isPairwiseIndependentHash (affineAuthCode F)
    (isPairwiseIndependentHash_affineAuthCode F) pS Fintype.one_lt_card

/-- **Tightness theorem for `affineAuthCode F`**: over any finite field `F`, the affine
authentication code under uniform keys and any source distribution `pS` attains exact equality
in the impersonation, substitution, and square-root key-space bounds:
`P_I = P_S = |F|⁻¹ = (√|F × F|)⁻¹`. -/
theorem stronglyUniversal_authCode_tight (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (pS : PMF F) :
    impersonationProb (affineAuthCode F).toAuthCode (PMF.uniformOfFintype (F × F)) =
        (Fintype.card F : ℝ)⁻¹ ∧
      substitutionProb (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))
          Fintype.one_lt_card =
        (Fintype.card F : ℝ)⁻¹ ∧
      max (impersonationProb (affineAuthCode F).toAuthCode (PMF.uniformOfFintype (F × F)))
          (substitutionProb (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))
            Fintype.one_lt_card) =
        (Real.sqrt (Fintype.card (F × F) : ℝ))⁻¹ := by
  have hPI := affineAuthCode_impersonationProb F
  have hPS := affineAuthCode_substitutionProb F pS
  refine ⟨hPI, hPS, ?_⟩
  rw [hPI, hPS, max_self, Fintype.card_prod, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Exact base-2 entropies for `affineAuthCode F` under uniform keys and any source prior `pS`:
`H(K) = 2 log₂ |F|`, `H(K | M) = log₂ |F|`, and `I(M; K) = log₂ |F|`, witnessing individual
sharpness of `simmons_impersonation_bound` and `simmons_substitution_bound`. -/
theorem affineAuthCode_entropies (F : Type*) [Field F] [Fintype F] (pS : PMF F) :
    PMF.entropy (PMF.uniformOfFintype (F × F)) = 2 * Real.logb 2 (Fintype.card F) ∧
      PMF.conditionalEntropy
          (authMsgKeyPMF (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))) =
        Real.logb 2 (Fintype.card F) ∧
      PMF.mutualInfo
          (authMsgKeyPMF (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))) =
        Real.logb 2 (Fintype.card F) := by
  classical
  have hF_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hHK : PMF.entropy (PMF.uniformOfFintype (F × F)) = 2 * Real.logb 2 (Fintype.card F) := by
    rw [PMF.entropy_uniform, Fintype.card_prod, Nat.cast_mul, Real.logb_mul hF_ne hF_ne]
    ring
  have hMI_ge : Real.logb 2 (Fintype.card F) ≤
      PMF.mutualInfo
        (authMsgKeyPMF (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))) := by
    have h := simmons_impersonation_logb_bound (affineAuthCode F).toAuthCode pS
      (PMF.uniformOfFintype (F × F))
    rw [affineAuthCode_impersonationProb F, Real.logb_inv] at h
    linarith
  have hCond_ge : Real.logb 2 (Fintype.card F) ≤
      PMF.conditionalEntropy
        (authMsgKeyPMF (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))) := by
    have h := simmons_substitution_logb_bound (affineAuthCode F).toAuthCode pS
      (PMF.uniformOfFintype (F × F)) Fintype.one_lt_card
    rw [affineAuthCode_substitutionProb F pS, Real.logb_inv] at h
    linarith
  have hsplit : PMF.mutualInfo
        (authMsgKeyPMF (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))) =
      PMF.entropy (PMF.uniformOfFintype (F × F)) -
        PMF.conditionalEntropy
          (authMsgKeyPMF (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F))) := by
    simpa only [authMsgKeyPMF_map_snd] using
      PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
        (authMsgKeyPMF (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F)))
  exact ⟨hHK, by linarith, by linarith⟩

/-! ### 5. Bridge to `Cslib.Crypto` One-Time MAC Unforgeability -/

/-- The tag family `(affineAuthCode F).tag` over any finite field `F` is `|F|⁻¹`-pairwise
unpredictable (`Cslib.Crypto.UHF.IsPairwiseUnpredictable`). -/
theorem isPairwiseUnpredictable_affineAuthCode {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    Cslib.Crypto.UHF.IsPairwiseUnpredictable (affineAuthCode F).tag (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hduf := IsDeltaUniversalHash.of_card_le
    (ι := F) (X := F) (Y := F) (hash := fun a s : F => a * s) (c := 1) fun s₁ s₂ hne d => by
    have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hne
    have hfilt : (Finset.univ.filter fun a : F => a * s₁ - a * s₂ = d) = {d * (s₁ - s₂)⁻¹} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => by
          have h' : a * (s₁ - s₂) = d := by linear_combination h
          rw [← h', mul_assoc, mul_inv_cancel₀ hsub, mul_one],
        fun h => by
          rw [h]
          have h' : d * (s₁ - s₂)⁻¹ * (s₁ - s₂) = d := by
            rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]
          linear_combination h'⟩
    rw [hfilt, Finset.card_singleton]
  rw [Nat.cast_one, one_div] at hduf
  exact Cslib.Crypto.UHF.isPairwiseUnpredictable_add_uniform hduf

/-- The tag map `(affineAuthCode F).tag` yields a `|F|⁻¹`-unforgeable one-time MAC against
arbitrary adaptive two-stage adversaries in `Cslib.Crypto.oneTimeForgeExperiment`. -/
theorem affineAuthCode_oneTimeForge_le {F σ : Type} [Field F] [Fintype F] [DecidableEq F]
    (Adv : Cslib.Crypto.TwoStage Unit F F (F × F) σ) :
    Cslib.ProbComp.eval
      (Cslib.Crypto.oneTimeForgeExperiment (Cslib.ProbComp.uniform (F × F))
        (fun k s => pure ((affineAuthCode F).tag k s))
        (fun k s t => decide ((affineAuthCode F).tag k s = t))
        (Adv.choose ()) Adv.guess) true ≤ (Fintype.card F : ℝ≥0∞)⁻¹ :=
  Cslib.Crypto.oneTimeForgeExperiment_hash_le isPairwiseUnpredictable_affineAuthCode Adv

/-- The tag map `(affineAuthCode F).tag` yields a `|F|⁻¹`-strongly-unforgeable one-time MAC
against arbitrary oracle adversaries (including `0`-query adversaries) in
`Cslib.Crypto.forgeExperiment`. -/
theorem affineAuthCode_forgeExperiment_freshPair_le {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (Adv : Unit → Cslib.ProbOracleComp (fun _ : F => F) (F × F)) :
    let _ : Inhabited F := ⟨0⟩
    Cslib.ProbComp.eval
      (Cslib.Crypto.forgeExperiment (((), ·) <$> Cslib.ProbComp.uniform (F × F))
        (Cslib.Crypto.Signer.ofSign (fun k s => pure ((affineAuthCode F).tag k s))).oneTime
        (fun _ k s t => decide ((affineAuthCode F).tag k s = t))
        Cslib.Crypto.freshPair Adv) true ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let _ : Inhabited F := ⟨0⟩
  exact Cslib.Crypto.forgeExperiment_hash_freshPair_le isPairwiseUnpredictable_affineAuthCode Adv

end Cslib.Crypto.Primitives.AuthCodes
