/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.Threshold.DKG

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Distributed Key Generation: Joint-Feldman Rushing Bias and GJKR `New-DKG`

**Intermediate step** complementing the non-rushing `Π_sdkg` model in
`CslibFrontier.Crypto.Protocols.Threshold.DKG` (tracked under #5684). This module formalizes two
components of Gennaro, Jarecki, Krawczyk, and Rabin's discrete-logarithm DKG analysis over an
arbitrary field `F` and `F`-module `G` (written additively):

1. **Joint-Feldman rushing-adversary bias attack:** when every dealer publishes `A_{i,0} = z_i • g`
   and the key is `y = ∑_{i ∈ QUAL} A_{i,0}`, a rushing corrupted dealer that sees the honest sum
   `Y` before deciding whether to disqualify itself induces `rushingKey g P Y z`. For every
   predicate `P` of density `p` on `G`, it forces `P` with probability exactly `2p - p²`
   (`rushingBias_prob_eq`), a strict bias `p(1 - p) > 0` for every non-trivial `P`
   (`rushingBias_gt_uniform`, `rushingBiasKeyDist_ne_uniform`), including `3/4` vs `1/2` for
   balanced predicates (`rushingBias_balanced`) and `(q - 1)(3q + 1)/(4q²)` vs `(q - 1)/(2q)` for
   odd-order near-balanced predicates (`rushingBias_balanced_odd`).
2. **GJKR `New-DKG` against rushing Phase-1 adversaries:** Phase 1 runs parallel Pedersen VSS
   dealings (`Shamir.Pedersen.Dealing`, `DealerCoins`), fixing `QUAL` via broadcast complaints
   (`qualOfComplaints`, `broadcast_qual_agree`); Phase 2 extracts the public key through Feldman
   commitments (`Shamir.Feldman.commit`), with public polynomial recovery for any cheating
   qualified dealer (`recoveryPoly`, `recoveredCommit`, `newDKG_phase2_recovery_unique`,
   `newDKG_phase2_recovery_verifiable`). We prove exact uniformity of the joint secret and public
   key (`newDKG_jointSecret_uniform`, `newDKG_publicKey_uniform`,
   `newDKG_publicKey_uniform_of_ne_zero`) and zero-error joint/conditional simulatability from the
   public key alone (`newDKG_realViewKeyDist_eq_simulated`, `newDKG_viewDist_eq_simDist`) against
   every computationally unbounded, randomized, rushing Phase-1 adversary that keeps all honest
   dealers in `QUAL`.

## Remaining gaps vs. full GJKR / [BonehShoup2023], Theorem 22.12 (tracked under #5684)

* **Abstracted Phase-1 extraction:** a rushing `Adversary` outputs the qualified set `out.qual`
  together with the corrupted dealers' effective Phase-1 polynomials `(out.secret, out.tail)`
  (justified algebraically by honest-majority recovery `newDKG_phase2_recovery_unique` /
  `newDKG_phase2_recovery_verifiable`), rather than running an interactive complaint/dispute
  protocol transcript with computational discrete-logarithm binding.
* **Standalone interface & no PPT certificate:** does not instantiate
  `Threshold.DKG.PerfectlySecure` for the full interactive multi-round protocol and supplies no
  `IsPPTOn` machine witness for the simulator (the simulation here is exact, information-theoretic,
  and zero-error).

## Main definitions

* `jointPublicKey`, `rushingKey`, `rushingBiasKeyDist`, `density`: Joint-Feldman key and the
  rushing-adversary key distribution.
* `qualOfComplaints`: qualified set computed from broadcast complaint counts.
* `jointSecret`, `jointShare`, `aggCommit`, `newDKGPublicKey`: aggregated `New-DKG` secret,
  shares, Phase-2 Feldman commitments, and public key.
* `recoveryPoly`, `recoveredCommit`: Phase-2 public polynomial/commitment recovery.
* `Phase1Outcome`, `Phase1View`, `Adversary`, `phase1View`, `dealerSecret`, `dealerTail`,
  `phase2Commit`, `KeepsHonest`, `jointSecretDist`, `publicKeyDist`: rushing Phase-1 model
  reusing `Threshold.DKG.DealerCoins` and `Shamir.Pedersen.Dealing`.
* `AdvView`, `realViewKeyDist`, `simPhase2Commit`, `simViewDist`: real `(view, pk)` law and the
  exact simulator reusing `Threshold.DKG.interpCoeffCommit`.

## Main results

* `honestSum_uniform`, `rushingBias_prob_eq`, `rushingBias_sub_uniform`,
  `rushingBias_gt_uniform`, `rushingBiasKeyDist_ne_uniform`, `rushingBias_balanced`,
  `rushingBias_balanced_odd`: exact Joint-Feldman rushing bias attack.
* `qual_authorized`, `honest_mem_qualOfComplaints`, `broadcast_qual_agree`: `QUAL` properties.
* `newDKG_verifyShare_honest`, `newDKG_reconstruct_eq_jointSecret`,
  `newDKG_publicKey_eq_jointSecret_smul`: `New-DKG` aggregation correctness.
* `newDKG_phase2_recovery_unique`, `newDKG_phase2_recovery_verifiable`: Phase-2 cheat recovery.
* `newDKG_jointSecret_uniform`, `newDKG_publicKey_uniform`, `newDKG_publicKey_uniform_of_ne_zero`:
  exact uniformity against rushing Phase-1 adversaries.
* `newDKG_realViewKeyDist_eq_simulated`, `newDKG_viewDist_eq_simDist`: exact zero-error joint and
  conditional simulation from the public key alone.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 22.4 (pp. 959–969, distributed key generation).
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991].
* R. Gennaro, S. Jarecki, H. Krawczyk, and T. Rabin, *Secure Distributed Key Generation for
  Discrete-Log Based Cryptosystems*, EUROCRYPT '99 (LNCS 1592, pp. 295–310) / J. Cryptology 20(1)
  (2007), pp. 51–83.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.DKG.GJKR

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG
open scoped NNReal ENNReal

/-! ### Part 1: Joint-Feldman DKG and the rushing-adversary bias attack -/

section JointFeldman

variable {F G : Type*}

/-- Joint public key of Pedersen's Joint-Feldman DKG: the sum of the published constant-term
commitments `A_{i,0} = z_i • g` of all dealers in the qualified set `QUAL`. -/
@[expose] def jointPublicKey {Party : Type*} [AddCommMonoid G] (A0 : Party → G)
    (QUAL : Finset Party) : G :=
  ∑ i ∈ QUAL, A0 i

variable [Ring F] [AddCommGroup G] [Module F G]

/-- Outcome of the rushing attack: after seeing the honest sum `Y`, the corrupted dealer with
committed contribution `z` stays in `QUAL` iff the resulting key `Y + z • g` satisfies `P`, and
disqualifies itself otherwise (leaving key `Y`). -/
@[expose] def rushingKey (g : G) (P : G → Bool) (Y : G) (z : F) : G :=
  if P (Y + z • g) = true then Y + z • g else Y

/-- The rushing key equals the Joint-Feldman public key for the qualified set the attacker induces.
-/
theorem rushingKey_eq_jointPublicKey {Party : Type*} [Fintype Party] [DecidableEq Party]
    (g : G) (P : G → Bool) (A0 : Party → G) (iStar : Party) (z : F) (hz : A0 iStar = z • g) :
    rushingKey g P (jointPublicKey A0 (Finset.univ.erase iStar)) z =
      jointPublicKey A0
        (if P (jointPublicKey A0 (Finset.univ.erase iStar) + z • g) = true then Finset.univ
          else Finset.univ.erase iStar) := by
  have huniv : jointPublicKey A0 Finset.univ =
      jointPublicKey A0 (Finset.univ.erase iStar) + z • g := by
    rw [jointPublicKey, jointPublicKey, ← Finset.add_sum_erase _ _ (Finset.mem_univ iStar), hz,
      add_comm]
  unfold rushingKey
  split_ifs <;> simp_all

/-- The rushing-adversary key distribution: the honest sum `Y ← U(G)` and the corrupted dealer's
committed contribution `z ← U(F)` are independent, and the key is `rushingKey g P Y z`. -/
@[expose] noncomputable def rushingBiasKeyDist (F : Type*) [Ring F] [Fintype F] [Module F G]
    [Fintype G] (g : G) (P : G → Bool) : PMF G :=
  (PMF.uniformOfFintype (G × F)).map fun yz => rushingKey g P yz.1 yz.2

/-- The density `p = |{y | P y}| / |G|` of a predicate on a finite type. -/
@[expose] noncomputable def density [Fintype G] (P : G → Bool) : ℝ :=
  ((Finset.univ.filter fun y => P y = true).card : ℝ) / Fintype.card G

/-- For a nonempty honest set `H` and uniform contributions, the honest partial key
`∑_{i ∈ H} z_i • g` is uniform whenever `a ↦ a • g` is bijective. -/
theorem honestSum_uniform {Party : Type*} [DecidableEq Party] [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) {H : Finset Party} (hH : H.Nonempty) :
    (PMF.uniformOfFintype (H → F)).map (fun z => ∑ i : H, z i • g) =
      PMF.uniformOfFintype G := by
  classical
  obtain ⟨i₀, hi₀⟩ := hH
  let f : (H → F) →+ G :=
    { toFun := fun z => ∑ i : H, z i • g
      map_zero' := by simp
      map_add' := fun z w => by simp [add_smul, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => by
    obtain ⟨a, rfl⟩ := hg.2 y
    exact ⟨Pi.single ⟨i₀, hi₀⟩ a, by simp [f, Pi.single_apply, ite_smul]⟩
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom f hf

private theorem card_filter_rushing [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool) :
    ((Finset.univ.filter fun yz : G × F => P (rushingKey g P yz.1 yz.2) = true).card : ℝ) =
      (Fintype.card G : ℝ) ^ 2 -
        ((Finset.univ.filter fun y : G => P y = false).card : ℝ) ^ 2 := by
  classical
  let e : G × F ≃ G × G :=
    { toFun := fun yz => (yz.1, yz.1 + yz.2 • g)
      invFun := fun ab => (ab.1, (Equiv.ofBijective _ hg).symm (ab.2 - ab.1))
      left_inv := fun yz => by
        have h := (Equiv.ofBijective _ hg).symm_apply_apply yz.2
        simp only [Equiv.ofBijective_apply] at h
        simp [h]
      right_inv := fun ab => by
        have h := (Equiv.ofBijective _ hg).apply_symm_apply (ab.2 - ab.1)
        simp only [Equiv.ofBijective_apply] at h
        simp [h] }
  let neg := Finset.univ.filter fun y : G => P y = false
  have hpred : ∀ yz : G × F, P (rushingKey g P yz.1 yz.2) = true ↔
      ¬ ((e yz).1 ∈ neg ∧ (e yz).2 ∈ neg) := fun yz => by
    simp only [rushingKey, e, neg, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp_all
  have hcard : (Finset.univ.filter fun yz : G × F => P (rushingKey g P yz.1 yz.2) = true).card =
      (Finset.univ.filter fun ab : G × G => ¬ (ab.1 ∈ neg ∧ ab.2 ∈ neg)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv hpred)
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G × G))) (fun ab : G × G => ab.1 ∈ neg ∧ ab.2 ∈ neg)
  have hprod : (Finset.univ.filter fun ab : G × G => ab.1 ∈ neg ∧ ab.2 ∈ neg) = neg ×ˢ neg := by
    ext ab; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_prod] at hcompl
  rw [hcard]
  have hsub : ((Finset.univ.filter fun ab : G × G => ¬ (ab.1 ∈ neg ∧ ab.2 ∈ neg)).card : ℝ) =
      (Fintype.card G : ℝ) * Fintype.card G - (neg.card : ℝ) * neg.card := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast hcompl
  rw [hsub]
  ring

/-- Exact rushing bias in Joint-Feldman DKG: for every predicate `P` of density `p`, the rushing
adversary forces `P` on the resulting key with probability `2p - p² = p + p(1 - p)`. -/
theorem rushingBias_prob_eq [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal =
      2 * density P - density P ^ 2 := by
  classical
  have hFG : Fintype.card F = Fintype.card G := Fintype.card_of_bijective hg
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (fun y : G => P y = true)
  have hneg : (Finset.univ.filter fun y : G => ¬ P y = true) =
      Finset.univ.filter fun y : G => P y = false := by
    ext y; simp
  rw [hneg, Finset.card_univ] at hsplit
  have hsplitR : ((Finset.univ.filter fun y : G => P y = false).card : ℝ) =
      Fintype.card G - (Finset.univ.filter fun y : G => P y = true).card := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast hsplit
  rw [rushingBiasKeyDist, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hpre : (Finset.univ.filter fun yz : G × F =>
      yz ∈ (fun yz : G × F => rushingKey g P yz.1 yz.2) ⁻¹' {y | P y = true}) =
      Finset.univ.filter fun yz : G × F => P (rushingKey g P yz.1 yz.2) = true := by
    ext yz; simp
  rw [hpre, card_filter_rushing g hg P, hsplitR, Fintype.card_prod, hFG, density]
  field_simp
  push_cast
  ring

/-- The uniform key satisfies `P` with probability `density P`. -/
theorem uniform_prob_eq [Fintype G] (P : G → Bool) :
    ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal = density P := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, density]
  congr 2

/-- The rushing bias over the uniform key is `p(1 - p)`. -/
theorem rushingBias_sub_uniform [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal -
        ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal =
      density P * (1 - density P) := by
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P]
  ring

/-- Strict rushing bias: for every non-trivial predicate (`0 < |{y | P y}| < |G|`), the rushing
adversary strictly increases the probability of `P` by `p(1 - p) > 0`. -/
theorem rushingBias_gt_uniform [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hpos : 0 < (Finset.univ.filter fun y => P y = true).card)
    (hlt : (Finset.univ.filter fun y => P y = true).card < Fintype.card G) :
    0 < density P * (1 - density P) ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal <
        ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hp0 : 0 < density P := div_pos (by exact_mod_cast hpos) hN
  have hp1 : density P < 1 := (div_lt_one hN).2 (by exact_mod_cast hlt)
  have hb : 0 < density P * (1 - density P) := mul_pos hp0 (by linarith)
  exact ⟨hb, by linarith [rushingBias_sub_uniform g hg P]⟩

/-- For every non-trivial predicate, the rushing key distribution is not uniform. -/
theorem rushingBiasKeyDist_ne_uniform [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hpos : 0 < (Finset.univ.filter fun y => P y = true).card)
    (hlt : (Finset.univ.filter fun y => P y = true).card < Fintype.card G) :
    rushingBiasKeyDist F g P ≠ PMF.uniformOfFintype G := fun heq => by
  have hlt' := (rushingBias_gt_uniform g hg P hpos hlt).2
  rw [heq] at hlt'
  exact lt_irrefl _ hlt'

/-- Balanced predicates: when `2 |{y | P y}| = |G|`, the rushing adversary forces `P` with
probability `3/4` instead of `1/2`. -/
theorem rushingBias_balanced [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y => P y = true).card = Fintype.card G) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal = 3 / 4 ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal = 1 / 2 := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hp : density P = 1 / 2 := by
    rw [density, div_eq_iff hN.ne']
    cast_linarith [hbal]
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P, hp]
  norm_num

/-- Odd-order near-balanced predicates: when `2 |{y | P y}| + 1 = |G|`, the rushing adversary
forces `P` with probability `(|G| - 1)(3|G| + 1) / (4|G|²)` instead of `(|G| - 1) / (2|G|)`. -/
theorem rushingBias_balanced_odd [Fintype F] [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (P : G → Bool)
    (hbal : 2 * (Finset.univ.filter fun y => P y = true).card + 1 = Fintype.card G) :
    ((rushingBiasKeyDist F g P).toOuterMeasure {y | P y = true}).toReal =
        ((Fintype.card G : ℝ) - 1) * (3 * Fintype.card G + 1) / (4 * (Fintype.card G : ℝ) ^ 2) ∧
      ((PMF.uniformOfFintype G).toOuterMeasure {y | P y = true}).toReal =
        ((Fintype.card G : ℝ) - 1) / (2 * Fintype.card G) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hk : ((Finset.univ.filter fun y => P y = true).card : ℝ) =
      ((Fintype.card G : ℝ) - 1) / 2 := by
    cast_linarith [hbal]
  rw [rushingBias_prob_eq g hg P, uniform_prob_eq P, density, hk]
  exact ⟨by field_simp; ring, by field_simp⟩

end JointFeldman

/-! ### Part 2: GJKR `New-DKG` qualified set, correctness, recovery, and rushing security -/

section QualifiedSet

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

private theorem honest_nonempty {F : Type*} [Zero F] (params : Shamir.Params F Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) : (Finset.univ \ I).Nonempty := by
  rw [← Finset.card_pos, Finset.card_univ_sdiff]
  have := params.threshold_lt_card
  omega

/-- If at most `t` parties are corrupted, `2t < n`, and no honest dealer is disqualified, then
`QUAL` is authorized and contains an honest dealer. -/
theorem qual_authorized {F : Type*} [Field F] (params : Shamir.Params F Party)
    {I QUAL : Finset Party} (hI : I.card ≤ params.threshold)
    (h2t : 2 * params.threshold < Fintype.card Party) (hHQ : Finset.univ \ I ⊆ QUAL) :
    Shamir.authorized params QUAL ∧ (Finset.univ \ I).Nonempty := by
  have hauth : Shamir.authorized params (Finset.univ \ I) := by
    rw [Shamir.authorized, Finset.card_univ_sdiff]
    omega
  exact ⟨hauth.trans (Finset.card_le_card hHQ), honest_nonempty params hI⟩

end QualifiedSet

section Broadcast

open Cslib.Crypto.Protocols.MPC

/-- Qualified set computed from broadcast complaint counts: `QUAL` consists of dealers with at most
`t` total complaints. -/
@[expose] def qualOfComplaints {m : ℕ} (t : ℕ) (complaints : Fin m → Fin m → ℕ) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => ∑ j, complaints j i ≤ t

/-- An honest dealer against whom only the (at most `t`) corrupted parties complain, each at most
once, stays in `qualOfComplaints t complaints`. -/
theorem honest_mem_qualOfComplaints {m t : ℕ} (complaints : Fin m → Fin m → ℕ)
    (I : Finset (Fin m)) (hI : I.card ≤ t) (i : Fin m) (hle : ∀ j, complaints j i ≤ 1)
    (hhon : ∀ j ∉ I, complaints j i = 0) : i ∈ qualOfComplaints t complaints := by
  simp only [qualOfComplaints, Finset.mem_filter, Finset.mem_univ, true_and]
  calc ∑ j, complaints j i = ∑ j ∈ I, complaints j i :=
        (Finset.sum_subset (Finset.subset_univ I) fun j _ hj => hhon j hj).symm
    _ ≤ ∑ _j ∈ I, 1 := Finset.sum_le_sum fun j _ => hle j
    _ = I.card := by simp
    _ ≤ t := hI

/-- Agreement on `QUAL`: when complaints are exchanged over the synchronous broadcast channel,
every pair of parties computes the same qualified set from the common broadcast transcript. -/
theorem broadcast_qual_agree {m : ℕ} {spec : MultiOracleSpec} {State : Fin m → Type} (t : ℕ)
    (payload : (i : Fin m) → State i → (Fin m → ℕ)) (msgs : Fin m → Fin m → ℕ) (i j : Fin m)
    (st_i : State i) (st_j : State j) :
    (broadcastSteps m (spec := spec) (Out := fun _ => Finset (Fin m)) payload
        (fun _ _ msgs => qualOfComplaints t msgs)).outputAt i st_i
        (receivedScheduleOfInbox i msgs (allPairs m)) =
      (broadcastSteps m (spec := spec) (Out := fun _ => Finset (Fin m)) payload
        (fun _ _ msgs => qualOfComplaints t msgs)).outputAt j st_j
        (receivedScheduleOfInbox j msgs (allPairs m)) := by
  rw [outputAt_broadcastSteps, outputAt_broadcastSteps]

end Broadcast

/-! #### Aggregation correctness -/

section Correctness

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- The joint secret `x = ∑_{i ∈ QUAL} z_i`. -/
@[expose] def jointSecret (QUAL : Finset Party) (z : Party → F) : F :=
  ∑ i ∈ QUAL, z i

/-- Party `j`'s aggregate secret share `x_j = ∑_{i ∈ QUAL} s_{ij}` over `QUAL`. -/
@[expose] noncomputable def jointShare (params : Shamir.Params F Party) (QUAL : Finset Party)
    (ω : Party → DealerCoins params) (j : Party) : F :=
  ∑ i ∈ QUAL, Shamir.share params (ω i).secretTail (ω i).secret j

/-- Aggregated Phase-2 Feldman commitments `A_k = ∑_{i ∈ QUAL} A_{i,k}`. -/
@[expose] def aggCommit {t : ℕ} (QUAL : Finset Party) (A : Party → Fin (t + 1) → G) :
    Fin (t + 1) → G :=
  fun k => ∑ i ∈ QUAL, A i k

/-- The `New-DKG` public key `y = A_0 = ∑_{i ∈ QUAL} A_{i,0}`. -/
@[expose] def newDKGPublicKey {t : ℕ} (QUAL : Finset Party) (A : Party → Fin (t + 1) → G) : G :=
  aggCommit QUAL A 0

private theorem aggCommit_eq_commit (params : Shamir.Params F Party) (g : G) (QUAL : Finset Party)
    (z : Party → F) (tail : Party → Shamir.Randomness params)
    (A : Party → Fin (params.threshold + 1) → G)
    (hA : ∀ i ∈ QUAL, A i = Shamir.Feldman.commit params g (tail i) (z i)) :
    aggCommit QUAL A =
      Shamir.Feldman.commit params g (∑ i ∈ QUAL, tail i) (jointSecret QUAL z) := by
  funext k
  simp only [aggCommit]
  rw [Finset.sum_congr rfl fun i hi => congrFun (hA i hi) k]
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [jointSecret, Finset.sum_smul]
  · simp [Finset.sum_smul, Finset.sum_apply]

/-- Every party's aggregate share passes Feldman verification against the aggregated Phase-2
commitments. -/
theorem newDKG_verifyShare_honest (params : Shamir.Params F Party) (g : G)
    (QUAL : Finset Party) (ω : Party → DealerCoins params)
    (A : Party → Fin (params.threshold + 1) → G)
    (hA : ∀ i ∈ QUAL, A i = Shamir.Feldman.commit params g (ω i).secretTail (ω i).secret)
    (j : Party) :
    Shamir.Feldman.verifyShare params g (aggCommit QUAL A) j (jointShare params QUAL ω j) := by
  rw [aggCommit_eq_commit params g QUAL (fun i => (ω i).secret) (fun i => (ω i).secretTail) A hA,
    jointShare, ← Shamir.share_sum]
  exact Shamir.Feldman.verifyShare_commit params g _ _ j

/-- Every authorized coalition reconstructs the joint secret from aggregate shares. -/
theorem newDKG_reconstruct_eq_jointSecret (params : Shamir.Params F Party)
    (QUAL : Finset Party) (ω : Party → DealerCoins params)
    {S : Finset Party} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S (fun j : S => jointShare params QUAL ω j.val) =
      jointSecret QUAL (fun i => (ω i).secret) := by
  have hsh : (fun j : S => jointShare params QUAL ω j.val) =
      fun j : S => Shamir.share params (∑ i ∈ QUAL, (ω i).secretTail)
        (jointSecret QUAL fun i => (ω i).secret) j.val :=
    funext fun j => (Shamir.share_sum QUAL params _ _ j.val).symm
  rw [hsh]
  exact Shamir.reconstruct_share_eq_secret params _ _ hS

/-- The `New-DKG` public key equals `jointSecret QUAL z • g`. -/
theorem newDKG_publicKey_eq_jointSecret_smul (params : Shamir.Params F Party) (g : G)
    (QUAL : Finset Party) (z : Party → F) (tail : Party → Shamir.Randomness params)
    (A : Party → Fin (params.threshold + 1) → G)
    (hA : ∀ i ∈ QUAL, A i = Shamir.Feldman.commit params g (tail i) (z i)) :
    newDKGPublicKey QUAL A = jointSecret QUAL z • g := by
  rw [newDKGPublicKey, aggCommit_eq_commit params g QUAL z tail A hA, Shamir.Feldman.commit_zero]

end Correctness

/-! #### Phase-2 cheat recovery -/

section Recovery

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Lagrange polynomial of degree `< T.card` interpolating `σ : T → F` on `T`. -/
@[expose] noncomputable def recoveryPoly (params : Shamir.Params F Party) (T : Finset Party)
    (σ : T → F) : _root_.Polynomial F :=
  open scoped Classical in
  Lagrange.interpolate T params.point fun i => if hi : i ∈ T then σ ⟨i, hi⟩ else 0

/-- Phase-2 Feldman commitments publicly recovered for a cheating dealer from shares `σ : T → F`.
-/
@[expose] noncomputable def recoveredCommit (params : Shamir.Params F Party) (g : G)
    (T : Finset Party) (σ : T → F) : Fin (params.threshold + 1) → G :=
  Shamir.Feldman.commitPoly params.threshold g (recoveryPoly params T σ)

/-- Phase-2 cheat-recovery uniqueness: if a dealer's Phase-1 shares on an authorized set `T` come
from a degree-`≤ t` polynomial `(tail, s)`, the publicly recovered commitments equal
`Shamir.Feldman.commit params g tail s`. -/
theorem newDKG_phase2_recovery_unique (params : Shamir.Params F Party) (g : G)
    {T : Finset Party} (hT : Shamir.authorized params T) (tail : Shamir.Randomness params)
    (s : F) :
    recoveredCommit params g T (fun j => Shamir.share params tail s j.val) =
      Shamir.Feldman.commit params g tail s := by
  classical
  rw [recoveredCommit, Shamir.Feldman.commit_eq_commitPoly]
  congr 1
  unfold recoveryPoly
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ params.point_injective.injOn ?_ fun i hi => by
    simp [hi, Shamir.share]
  exact lt_of_lt_of_le
    (Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ s _ tail)
    (by exact_mod_cast hT)

/-- Recovery under Pedersen verification: from `t + 1` share pairs verified against any Phase-1
Pedersen commitment vector `C`, the recovered Feldman commitments satisfy
`recoveredCommit_k + (recoveryPoly blinding).coeff k • h = C k` (via
`Shamir.Feldman.commit_entry_eq_sum_coeff_basis_smul`) and pass Feldman verification on every
share in `T`. -/
theorem newDKG_phase2_recovery_verifiable (params : Shamir.Params F Party) (g h : G)
    (C : Fin (params.threshold + 1) → G) {T : Finset Party}
    (hT : T.card = params.threshold + 1) (σ : T → Shamir.Pedersen.Share F)
    (hσ : ∀ i : T, Shamir.Pedersen.verifyShare params g h C i.val (σ i).value (σ i).blinding) :
    (∀ k, recoveredCommit params g T (fun i => (σ i).value) k +
        (recoveryPoly params T (fun i => (σ i).blinding)).coeff k.val • h = C k) ∧
      ∀ i : T, Shamir.Feldman.verifyShare params g
        (recoveredCommit params g T (fun i => (σ i).value)) i.val (σ i).value := by
  classical
  have hinj : Set.InjOn params.point (T : Set Party) := params.point_injective.injOn
  refine ⟨fun k => ?_, fun i => ?_⟩
  · rw [Shamir.Feldman.commit_entry_eq_sum_coeff_basis_smul params C hT k]
    simp only [recoveredCommit, Shamir.Feldman.commitPoly, recoveryPoly,
      Lagrange.interpolate_apply, _root_.Polynomial.finsetSum_coeff, _root_.Polynomial.coeff_C_mul,
      Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [hj, ↓reduceDIte]
    rw [← (hσ ⟨j, hj⟩ : _ = _), smul_add, smul_smul, smul_smul, mul_comm _ (σ ⟨j, hj⟩).value,
      mul_comm _ (σ ⟨j, hj⟩).blinding]
  · have hdeg : (recoveryPoly params T fun j => (σ j).value).degree <
        (params.threshold + 1 : WithBot ℕ) := by
      rw [recoveryPoly]
      have hlt := Lagrange.degree_interpolate_lt
        (fun j => if hj : j ∈ T then (σ ⟨j, hj⟩).value else 0) hinj
      rw [hT] at hlt
      exact_mod_cast hlt
    rw [Shamir.Feldman.verifyShare, recoveredCommit,
      Shamir.Feldman.evalCommit_commitPoly g hdeg (params.point i.val),
      recoveryPoly, Lagrange.eval_interpolate_at_node _ hinj i.property]
    simp [i.property]

end Recovery

/-! #### Probabilistic model of `New-DKG` against rushing Phase-1 adversaries -/

section Experiment

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]

private noncomputable def dealerDealing (params : Shamir.Params F Party) (g h : G)
    (K : Finset Party) (c : DealerCoins params) :
    Shamir.Pedersen.Dealing F G K params.threshold where
  commitments := Shamir.Pedersen.commit params g h c.secretTail c.secret c.blindTail c.blind
  shares j :=
    ⟨Shamir.share params c.secretTail c.secret j.val,
     Shamir.share params c.blindTail c.blind j.val⟩

private def coinsEquiv (params : Shamir.Params F Party) :
    DealerCoins params ≃ F × (F × Shamir.Randomness params × Shamir.Randomness params) where
  toFun c := (c.secret, (c.blind, c.secretTail, c.blindTail))
  invFun p := ⟨p.1, p.2.2.1, p.2.1, p.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

omit [DecidableEq Party] in
private theorem uniform_coins_bind_dealing {β : Type*} (params : Shamir.Params F Party) (g h : G)
    {K : Finset Party} (hK : K.card ≤ params.threshold) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    (k : F → Shamir.Pedersen.Dealing F G K params.threshold → PMF β) :
    ((PMF.uniformOfFintype (DealerCoins params)).bind fun c =>
        k c.secret (dealerDealing params g h K c)) =
      (PMF.uniformOfFintype F).bind fun s =>
        (Shamir.Pedersen.coalitionViewDist params g h K 0).bind (k s) := by
  have h_eq : ∀ s : F, (Shamir.Pedersen.coalitionViewDist params g h K 0).bind (k s) =
      (PMF.uniformOfFintype (F × Shamir.Randomness params × Shamir.Randomness params)).bind
        fun ⟨b, st, bt⟩ => k s (dealerDealing params g h K ⟨s, st, b, bt⟩) := fun s => by
    rw [Shamir.Pedersen.coalitionViewDist_eq params hh K hK 0 s,
      Shamir.Pedersen.coalitionViewDist, Shamir.Pedersen.dealDist, PMF.map_comp, PMF.bind_map]
    rfl
  simp_rw [h_eq]
  relabel_uniform (coinsEquiv params) with c

/-- Decisions of a rushing adversary at the end of Phase 1. -/
structure Phase1Outcome (F Party : Type*) (t : ℕ) where
  /-- Qualified dealer set `QUAL`. -/
  qual : Finset Party
  /-- Effective constant terms `z_i` of the corrupted dealers' polynomials. -/
  secret : Party → F
  /-- Effective tail coefficients of the corrupted dealers' polynomials. -/
  tail : Party → Fin t → F

/-- Adversary's Phase-1 view: every honest dealer's `Pedersen.Dealing` restricted to `I`. -/
abbrev Phase1View (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) : Type _ :=
  (Finset.univ \ I : Finset Party) → Shamir.Pedersen.Dealing F G I params.threshold

/-- Rushing Phase-1 adversary: randomized, computationally unbounded map from `Phase1View` to
`Phase1Outcome`. -/
abbrev Adversary (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) : Type _ :=
  Phase1View params G I → PMF (Phase1Outcome F Party params.threshold)

/-- Phase-1 view generated by the dealers' coins `ω`. -/
@[expose] noncomputable def phase1View (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (ω : Party → DealerCoins params) : Phase1View params G I :=
  fun i =>
    { commitments := Shamir.Pedersen.commit params g h (ω i.val).secretTail (ω i.val).secret
        (ω i.val).blindTail (ω i.val).blind
      shares j :=
        ⟨Shamir.share params (ω i.val).secretTail (ω i.val).secret j.val,
         Shamir.share params (ω i.val).blindTail (ω i.val).blind j.val⟩ }

/-- Dealer `i`'s secret: chosen by `out` for `i ∈ I`, from `ω` otherwise. -/
@[expose] def dealerSecret (params : Shamir.Params F Party) (I : Finset Party)
    (ω : Party → DealerCoins params) (out : Phase1Outcome F Party params.threshold) (i : Party) :
    F :=
  if i ∈ I then out.secret i else (ω i).secret

/-- Dealer `i`'s tail coefficients: chosen by `out` for `i ∈ I`, from `ω` otherwise. -/
@[expose] def dealerTail (params : Shamir.Params F Party) (I : Finset Party)
    (ω : Party → DealerCoins params) (out : Phase1Outcome F Party params.threshold) (i : Party) :
    Shamir.Randomness params :=
  if i ∈ I then out.tail i else (ω i).secretTail

/-- Phase-2 Feldman commitments of every dealer. -/
@[expose] def phase2Commit (params : Shamir.Params F Party) (g : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (out : Phase1Outcome F Party params.threshold) :
    Party → Fin (params.threshold + 1) → G :=
  fun i => Shamir.Feldman.commit params g (dealerTail params I ω out i)
    (dealerSecret params I ω out i)

/-- The adversary never disqualifies an honest dealer (cf. `honest_mem_qualOfComplaints`). -/
@[expose] def KeepsHonest {params : Shamir.Params F Party} {I : Finset Party}
    (adv : Adversary params G I) : Prop :=
  ∀ v, ∀ out ∈ (adv v).support, Finset.univ \ I ⊆ out.qual

/-- Law of the `New-DKG` joint secret `∑_{i ∈ QUAL} z_i` against rushing `adv`. -/
@[expose] noncomputable def jointSecretDist (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (adv : Adversary params G I) : PMF F :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      jointSecret out.qual (dealerSecret params I ω out)

/-- Law of the `New-DKG` public key `∑_{i ∈ QUAL} A_{i,0}` against rushing `adv`. -/
@[expose] noncomputable def publicKeyDist (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (adv : Adversary params G I) : PMF G :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      newDKGPublicKey out.qual (phase2Commit params g I ω out)

private noncomputable def viewWith (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (i₀ : Party)
    (v : Shamir.Pedersen.Dealing F G I params.threshold) : Phase1View params G I :=
  fun i => if i.val = i₀ then v else dealerDealing params g h I (ω i.val)

omit [Fintype F] in
private theorem phase1View_update (params : Shamir.Params F Party) (g h : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (i₀ : Party) (x : DealerCoins params) :
    phase1View params g h I (Function.update ω i₀ x) =
      viewWith params g h I ω i₀ (dealerDealing params g h I x) := by
  funext i
  by_cases hi : i.val = i₀ <;> simp [phase1View, viewWith, dealerDealing, hi]

omit [Fintype F] in
private theorem phase2Commit_update_of_ne (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (ω : Party → DealerCoins params)
    (out : Phase1Outcome F Party params.threshold) {i₀ k : Party} (x : DealerCoins params)
    (hk : k ≠ i₀) :
    phase2Commit params g I (Function.update ω i₀ x) out k = phase2Commit params g I ω out k := by
  simp [phase2Commit, dealerSecret, dealerTail, Function.update_of_ne hk]

omit [Fintype F] in
private theorem phase2Commit_update_self (params : Shamir.Params F Party) (g : G)
    {I : Finset Party} (ω : Party → DealerCoins params)
    (out : Phase1Outcome F Party params.threshold) {i₀ : Party} (hi₀ : i₀ ∉ I)
    (x : DealerCoins params) :
    phase2Commit params g I (Function.update ω i₀ x) out i₀ =
      Shamir.Feldman.commit params g x.secretTail x.secret := by
  simp [phase2Commit, dealerSecret, dealerTail, hi₀]

private theorem uniform_bind_map_add (M : PMF F) :
    (PMF.uniformOfFintype F).bind (fun s => M.map (s + ·)) = PMF.uniformOfFintype F := by
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  drop_uniform with w
  rw [show (fun a => (PMF.pure ∘ fun x => a + x) w) = PMF.pure ∘ (· + w) from rfl,
    PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.uniformOfFintype_map_add_right w

/-- **Intermediate step** (tracked under #5684): exact uniformity of the `New-DKG` joint secret
against every randomized, computationally unbounded, rushing Phase-1 adversary that keeps all
honest dealers in `QUAL`, whenever `|I| ≤ params.threshold` and `h = γ • g` with `γ ≠ 0`. -/
theorem newDKG_jointSecret_uniform (params : Shamir.Params F Party) (g h : G)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    jointSecretDist params g h I adv = PMF.uniformOfFintype F := by
  obtain ⟨i₀, hi₀⟩ := honest_nonempty params hI
  have hi₀I : i₀ ∉ I := (Finset.mem_sdiff.mp hi₀).2
  rw [jointSecretDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => i₀) (fun _ _ => rfl)]
  drop_uniform with ω
  let K : Shamir.Pedersen.Dealing F G I params.threshold → PMF F := fun v =>
    (adv (viewWith params g h I ω i₀ v)).map fun out =>
      jointSecret (out.qual.erase i₀) (dealerSecret params I ω out)
  have hx : ∀ x : DealerCoins params,
      ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
        jointSecret out.qual (dealerSecret params I (Function.update ω i₀ x) out)) =
        (K (dealerDealing params g h I x)).map (x.secret + ·) := fun x => by
    rw [phase1View_update, PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun out hout => ?_
    change ∑ k ∈ out.qual, dealerSecret params I (Function.update ω i₀ x) out k =
      x.secret + ∑ k ∈ out.qual.erase i₀, dealerSecret params I ω out k
    rw [← Finset.add_sum_erase _ _ (hadv _ out hout hi₀)]
    congr 1
    · simp [dealerSecret, hi₀I]
    · exact Finset.sum_congr rfl fun k hk => by
        simp [dealerSecret, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp_rw [hx]
  rw [uniform_coins_bind_dealing params g h hI hh (fun s v => (K v).map (s + ·))]
  simp_rw [← PMF.map_bind]
  exact uniform_bind_map_add _

/-- Exact uniformity of the `New-DKG` public key against every rushing Phase-1 adversary whenever
`a ↦ a • g` is bijective and `h = γ • g` with `γ ≠ 0`. -/
theorem newDKG_publicKey_uniform [Fintype G] (params : Shamir.Params F Party) (g h : G)
    (hg : Function.Bijective fun a : F => a • g)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    publicKeyDist params g h I adv = PMF.uniformOfFintype G := by
  have hmap : publicKeyDist params g h I adv = (jointSecretDist params g h I adv).map (· • g) := by
    rw [publicKeyDist, jointSecretDist, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ω => ?_)
    rw [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun out =>
      newDKG_publicKey_eq_jointSecret_smul params g out.qual _ _ _ fun _ _ => rfl)
  rw [hmap, newDKG_jointSecret_uniform params g h hI hh adv hadv]
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hg)

end Experiment

/-- Prime-order group family instantiation: for any second generator `h ≠ 0`, the `New-DKG` public
key is exactly uniform against every rushing Phase-1 adversary keeping honest dealers in `QUAL`. -/
theorem newDKG_publicKey_uniform_of_ne_zero (Fam : PrimeOrderGroupFamily) (d : Fam.Desc)
    [Fintype (Fam.Carrier d)] {Party : Type*} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (Fam.order d)) Party) {h : Fam.Carrier d} (hh : h ≠ 0)
    {I : Finset Party} (hI : I.card ≤ params.threshold)
    (adv : Adversary params (Fam.Carrier d) I) (hadv : KeepsHonest adv) :
    publicKeyDist params (Fam.generator d) h I adv = PMF.uniformOfFintype (Fam.Carrier d) := by
  obtain ⟨γ, hγ⟩ := Fam.smul_generator_surjective d h
  have hγ0 : γ ≠ 0 := by rintro rfl; exact hh (by simpa using hγ.symm)
  exact newDKG_publicKey_uniform params (Fam.generator d) h (Fam.smul_generator_bijective d) hI
    ⟨γ, hγ0, hγ.symm⟩ adv hadv

/-! #### Zero-error simulation of the adversary's view from the public key -/

section Simulation

variable {F Party G : Type*} [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]

/-- Complete view of the rushing `New-DKG` adversary: Phase-1 view, its own Phase-1 decisions, and
honest dealers' Phase-2 Feldman commitments. -/
@[ext] structure AdvView (params : Shamir.Params F Party) (G : Type*) (I : Finset Party) where
  /-- Honest dealers' Phase-1 Pedersen dealings restricted to `I`. -/
  phase1 : Phase1View params G I
  /-- Adversary's Phase-1 decisions (`QUAL` and corrupt effective polynomials). -/
  outcome : Phase1Outcome F Party params.threshold
  /-- Honest dealers' Phase-2 Feldman commitments. -/
  phase2 : (Finset.univ \ I : Finset Party) → Fin (params.threshold + 1) → G

/-- Joint law of `(view, publicKey)` in a real `New-DKG` execution. -/
@[expose] noncomputable def realViewKeyDist (params : Shamir.Params F Party) (g h : G)
    (I : Finset Party) (adv : Adversary params G I) : PMF (AdvView params G I × G) :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      (⟨phase1View params g h I ω, out, fun i => phase2Commit params g I ω out i.val⟩,
        newDKGPublicKey out.qual (phase2Commit params g I ω out))

private noncomputable def simCommit (params : Shamir.Params F Party) (g : G) (J : Finset Party)
    (pk0 : G) (shares : J → F) : Fin (params.threshold + 1) → G :=
  interpCoeffCommit params J pk0 fun i => if hi : i ∈ J then shares ⟨i, hi⟩ • g else 0

omit [Fintype F] in
private theorem simCommit_eq_commit (params : Shamir.Params F Party) (g : G) {J : Finset Party}
    (hJ : params.threshold ≤ J.card) (tail : Shamir.Randomness params) (s : F) :
    simCommit params g J (s • g) (fun l : J => Shamir.share params tail s l.val) =
      Shamir.Feldman.commit params g tail s := by
  funext k
  have hcongr : simCommit params g J (s • g) (fun l : J => Shamir.share params tail s l.val) k =
      interpCoeffCommit params J (s • g) (fun i => Shamir.share params tail s i • g) k := by
    unfold simCommit interpCoeffCommit
    congr 1
    exact Finset.sum_congr rfl fun l hl => by simp [hl]
  rw [hcongr]
  exact interpCoeffCommit_eq_coeff_smul params hJ g s tail k

/-- GJKR simulator's Phase-2 broadcasts on target key `y`: every honest dealer `i ≠ i₀` commits
honestly, while `i₀`'s Feldman commitments are interpolated via `Threshold.DKG.interpCoeffCommit`
from `y - ∑_{k ∈ QUAL \ {i₀}} A_{k,0}` and `i₀`'s Phase-1 shares on `J ⊇ I` (`|J| = t`). -/
@[expose] noncomputable def simPhase2Commit (params : Shamir.Params F Party) (g : G)
    (I J : Finset Party) (i₀ : Party) (ω : Party → DealerCoins params)
    (out : Phase1Outcome F Party params.threshold) (y : G) :
    (Finset.univ \ I : Finset Party) → Fin (params.threshold + 1) → G :=
  fun i => if i.val = i₀ then
      interpCoeffCommit params J
        (y - ∑ k ∈ out.qual.erase i₀, phase2Commit params g I ω out k 0)
        (fun j => if _ : j ∈ J then
          Shamir.share params (ω i₀).secretTail (ω i₀).secret j • g else 0)
    else phase2Commit params g I ω out i.val

/-- GJKR simulator on target public key `y`. -/
@[expose] noncomputable def simViewDist (params : Shamir.Params F Party) (g h : G)
    (I J : Finset Party) (i₀ : Party) (adv : Adversary params G I) (y : G) :
    PMF (AdvView params G I) :=
  (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
    (adv (phase1View params g h I ω)).map fun out =>
      ⟨phase1View params g h I ω, out, simPhase2Commit params g I J i₀ ω out y⟩

private noncomputable def honestCommitsWith (params : Shamir.Params F Party) (g : G)
    (I : Finset Party) (ω : Party → DealerCoins params) (i₀ : Party)
    (out : Phase1Outcome F Party params.threshold) (a : Fin (params.threshold + 1) → G) :
    (Finset.univ \ I : Finset Party) → Fin (params.threshold + 1) → G :=
  fun i => if i.val = i₀ then a else phase2Commit params g I ω out i.val

private def restKey (params : Shamir.Params F Party) (g : G) (I : Finset Party)
    (ω : Party → DealerCoins params) (i₀ : Party) (out : Phase1Outcome F Party params.threshold) :
    G :=
  ∑ k ∈ out.qual.erase i₀, phase2Commit params g I ω out k 0

private def projDealing {params : Shamir.Params F Party} {I J : Finset Party} (hIJ : I ⊆ J)
    (w : Shamir.Pedersen.Dealing F G J params.threshold) :
    Shamir.Pedersen.Dealing F G I params.threshold where
  commitments := w.commitments
  shares j := w.shares ⟨j.val, hIJ j.property⟩

private noncomputable def simBody (params : Shamir.Params F Party) (g h : G)
    {I J : Finset Party} (hIJ : I ⊆ J) (i₀ : Party) (adv : Adversary params G I)
    (ω : Party → DealerCoins params) (w : Shamir.Pedersen.Dealing F G J params.threshold)
    (y : G) : PMF (AdvView params G I × G) :=
  (adv (viewWith params g h I ω i₀ (projDealing hIJ w))).map fun out =>
    (⟨viewWith params g h I ω i₀ (projDealing hIJ w), out,
      honestCommitsWith params g I ω i₀ out
        (simCommit params g J (y - restKey params g I ω i₀ out)
          (fun l => (w.shares l).value))⟩, y)

omit [Fintype F] in
private theorem realBody_eq (params : Shamir.Params F Party) (g h : G) {I J : Finset Party}
    (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card) {i₀ : Party} (hi₀ : i₀ ∈ Finset.univ \ I)
    (adv : Adversary params G I) (hadv : KeepsHonest adv) (ω : Party → DealerCoins params)
    (x : DealerCoins params) :
    ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
      (({ phase1 := phase1View params g h I (Function.update ω i₀ x)
          outcome := out
          phase2 := fun i => phase2Commit params g I (Function.update ω i₀ x) out i.val } :
          AdvView params G I),
        newDKGPublicKey out.qual (phase2Commit params g I (Function.update ω i₀ x) out))) =
      (adv (viewWith params g h I ω i₀ (projDealing hIJ (dealerDealing params g h J x)))).map
        fun out =>
          (({ phase1 := viewWith params g h I ω i₀ (projDealing hIJ (dealerDealing params g h J x))
              outcome := out
              phase2 := honestCommitsWith params g I ω i₀ out
                (simCommit params g J (x.secret • g)
                  (fun l => ((dealerDealing params g h J x).shares l).value)) } :
              AdvView params G I),
            x.secret • g + restKey params g I ω i₀ out) := by
  have hi₀I : i₀ ∉ I := (Finset.mem_sdiff.mp hi₀).2
  have hproj : dealerDealing params g h I x = projDealing hIJ (dealerDealing params g h J x) := rfl
  have hsim : simCommit params g J (x.secret • g)
      (fun l => ((dealerDealing params g h J x).shares l).value) =
      Shamir.Feldman.commit params g x.secretTail x.secret :=
    simCommit_eq_commit params g hJ x.secretTail x.secret
  rw [phase1View_update, hproj, hsim]
  refine PMF.map_congr_on_support _ _ _ fun out hout => ?_
  have hq : i₀ ∈ out.qual := hadv _ out hout hi₀
  refine Prod.ext (AdvView.ext rfl rfl (funext fun i => ?_)) ?_
  · by_cases hi : i.val = i₀
    · simp only [honestCommitsWith, hi, ↓reduceIte]
      exact phase2Commit_update_self params g ω out hi₀I x
    · simp only [honestCommitsWith, hi, ↓reduceIte]
      exact phase2Commit_update_of_ne params g I ω out x hi
  · simp only [newDKGPublicKey, aggCommit, restKey]
    rw [← Finset.add_sum_erase _ _ hq, phase2Commit_update_self params g ω out hi₀I x,
      Shamir.Feldman.commit_zero]
    exact congrArg (x.secret • g + ·) (Finset.sum_congr rfl fun k hk =>
      congrFun (phase2Commit_update_of_ne params g I ω out x (Finset.ne_of_mem_erase hk)) 0)

omit [Fintype F] in
private theorem simBody_eq (params : Shamir.Params F Party) (g h : G) {I J : Finset Party}
    (hIJ : I ⊆ J) (i₀ : Party) (adv : Adversary params G I) (ω : Party → DealerCoins params)
    (x : DealerCoins params) (y : G) :
    ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
      (⟨phase1View params g h I (Function.update ω i₀ x), out,
        simPhase2Commit params g I J i₀ (Function.update ω i₀ x) out y⟩ :
        AdvView params G I)).map (·, y) =
      simBody params g h hIJ i₀ adv ω (dealerDealing params g h J x) y := by
  have hproj : dealerDealing params g h I x = projDealing hIJ (dealerDealing params g h J x) := rfl
  rw [PMF.map_comp, phase1View_update, hproj, simBody]
  refine congrArg (PMF.map · _) (funext fun out => Prod.ext (AdvView.ext rfl rfl (funext fun i =>
    ?_)) rfl)
  by_cases hi : i.val = i₀
  · have hrest : ∑ k ∈ out.qual.erase i₀,
        phase2Commit params g I (Function.update ω i₀ x) out k 0 = restKey params g I ω i₀ out :=
      Finset.sum_congr rfl fun k hk =>
        congrFun (phase2Commit_update_of_ne params g I ω out x (Finset.ne_of_mem_erase hk)) 0
    simp only [Function.comp_apply, simPhase2Commit, simCommit, dealerDealing, honestCommitsWith,
      hi, ↓reduceIte, hrest, Function.update_self]
  · simp only [Function.comp_apply, simPhase2Commit, honestCommitsWith, hi, ↓reduceIte]
    exact phase2Commit_update_of_ne params g I ω out x hi

private theorem uniform_smul_shift {β γ : Type*} [Fintype G] (g : G)
    (hg : Function.Bijective fun a : F => a • g) (M : PMF β) (R : β → G) (f : β → G → γ) :
    ((PMF.uniformOfFintype F).bind fun s => M.map fun b => f b (s • g + R b)) =
      (PMF.uniformOfFintype G).bind fun y => M.map fun b => f b y := by
  have h1 : (PMF.uniformOfFintype F).map (fun s : F => s • g) = PMF.uniformOfFintype G :=
    PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hg)
  have hunif : ∀ b, (PMF.uniformOfFintype F).map (fun s : F => s • g + R b) =
      PMF.uniformOfFintype G := fun b => by
    rw [show (fun s : F => s • g + R b) = (· + R b) ∘ (fun s : F => s • g) from rfl,
      ← PMF.map_comp, h1]
    exact Cslib.Probability.PMF.uniformOfFintype_map_add_right (R b)
  simp only [← PMF.bind_pure_comp]
  rw [PMF.bind_comm _ M, PMF.bind_comm _ M]
  refine congrArg (M.bind) (funext fun b => ?_)
  rw [← hunif b, PMF.bind_map]
  rfl

/-- **Intermediate step** (tracked under #5684): zero-error joint simulatability of `New-DKG` from
a uniformly random public key against every rushing Phase-1 adversary that keeps all honest dealers
in `QUAL`, whenever `I ⊆ J`, `|J| = params.threshold`, `a ↦ a • g` is bijective, and `h = γ • g`
with `γ ≠ 0`. -/
theorem newDKG_realViewKeyDist_eq_simulated [Fintype G] (params : Shamir.Params F Party)
    (g h : G) (hg : Function.Bijective fun a : F => a • g) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    {I J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold) {i₀ : Party}
    (hi₀ : i₀ ∈ Finset.univ \ I) (adv : Adversary params G I) (hadv : KeepsHonest adv) :
    realViewKeyDist params g h I adv =
      (PMF.uniformOfFintype G).bind fun y =>
        (simViewDist params g h I J i₀ adv y).map (·, y) := by
  have hreal : ∀ ω : Party → DealerCoins params,
      ((PMF.uniformOfFintype (DealerCoins params)).bind fun x =>
        (adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          (⟨phase1View params g h I (Function.update ω i₀ x), out,
            fun i => phase2Commit params g I (Function.update ω i₀ x) out i.val⟩,
            newDKGPublicKey out.qual (phase2Commit params g I (Function.update ω i₀ x) out))) =
        (Shamir.Pedersen.coalitionViewDist params g h J 0).bind fun w =>
          (PMF.uniformOfFintype G).bind fun y => simBody params g h hIJ i₀ adv ω w y := fun ω => by
    simp_rw [realBody_eq params g h hIJ hJ.ge hi₀ adv hadv ω]
    rw [uniform_coins_bind_dealing params g h hJ.le hh (fun s w =>
      (adv (viewWith params g h I ω i₀ (projDealing hIJ w))).map fun out =>
        (({ phase1 := viewWith params g h I ω i₀ (projDealing hIJ w)
            outcome := out
            phase2 := honestCommitsWith params g I ω i₀ out
              (simCommit params g J (s • g) (fun l => (w.shares l).value)) } :
            AdvView params G I),
          s • g + restKey params g I ω i₀ out))]
    pmf_swap
    rename_i w
    simpa only [simBody, add_sub_cancel_right] using uniform_smul_shift g hg
      (adv (viewWith params g h I ω i₀ (projDealing hIJ w))) (restKey params g I ω i₀)
      (fun out Y => (({ phase1 := viewWith params g h I ω i₀ (projDealing hIJ w)
                        outcome := out
                        phase2 := honestCommitsWith params g I ω i₀ out
                          (simCommit params g J (Y - restKey params g I ω i₀ out)
                            (fun l => (w.shares l).value)) } : AdvView params G I), Y))
  have hsim : ∀ (ω : Party → DealerCoins params) (y : G),
      ((PMF.uniformOfFintype (DealerCoins params)).bind fun x =>
        ((adv (phase1View params g h I (Function.update ω i₀ x))).map fun out =>
          (⟨phase1View params g h I (Function.update ω i₀ x), out,
            simPhase2Commit params g I J i₀ (Function.update ω i₀ x) out y⟩ :
            AdvView params G I)).map (·, y)) =
        (Shamir.Pedersen.coalitionViewDist params g h J 0).bind fun w =>
          simBody params g h hIJ i₀ adv ω w y := fun ω y => by
    simp_rw [simBody_eq params g h hIJ i₀ adv ω _ y]
    rw [uniform_coins_bind_dealing params g h hJ.le hh
      (fun _ w => simBody params g h hIJ i₀ adv ω w y), PMF.bind_const]
  rw [realViewKeyDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
    (fun _ => i₀) (fun _ _ => rfl)]
  simp_rw [hreal]
  have hrhs : ∀ y : G, (simViewDist params g h I J i₀ adv y).map (·, y) =
      (PMF.uniformOfFintype (Party → DealerCoins params)).bind fun ω =>
        (Shamir.Pedersen.coalitionViewDist params g h J 0).bind fun w =>
          simBody params g h hIJ i₀ adv ω w y := fun y => by
    rw [simViewDist, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
      (fun _ => i₀) (fun _ _ => rfl), PMF.map_bind]
    simp_rw [PMF.map_bind, hsim]
  simp_rw [hrhs]
  rw [PMF.bind_comm (PMF.uniformOfFintype G)]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

/-- Zero-error conditional simulation: for every adversary view `v` and public key `y`,
`Pr_real[view = v ∧ key = y] = |G|⁻¹ * Pr_sim(y)[view = v]`. -/
theorem newDKG_viewDist_eq_simDist [Fintype G] (params : Shamir.Params F Party)
    (g h : G) (hg : Function.Bijective fun a : F => a • g) (hh : ∃ γ : F, γ ≠ 0 ∧ h = γ • g)
    {I J : Finset Party} (hIJ : I ⊆ J) (hJ : J.card = params.threshold) {i₀ : Party}
    (hi₀ : i₀ ∈ Finset.univ \ I) (adv : Adversary params G I) (hadv : KeepsHonest adv)
    (v : AdvView params G I) (y : G) :
    realViewKeyDist params g h I adv (v, y) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * simViewDist params g h I J i₀ adv y v := by
  rw [newDKG_realViewKeyDist_eq_simulated params g h hg hh hIJ hJ hi₀ adv hadv,
    PMF.bind_apply, tsum_eq_single y]
  · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_eq_single v]
    · simp
    · intro v' hv'; simp [Ne.symm hv']
  · intro y' hy'; simp [PMF.map_apply, Ne.symm hy']

end Simulation

end Cslib.Crypto.Protocols.Threshold.DKG.GJKR
