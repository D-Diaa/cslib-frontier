/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Crypto.Protocols.Threshold.DKG
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.UniformRelabel

/-!
# Threshold BLS Signatures: Algebraic Core and Typed Fixed-Group ROM Reduction

**Intermediate step** toward [BonehShoup2023], Theorems 22.4 and 22.5 (pp. 937–938; tracked under
#5684): this module formalizes the non-interactive threshold BLS signature scheme (Boldyreva, PKC
2003; [BonehShoup2023], §22.2) over Shamir secret sharing (`Shamir`), Feldman polynomial
commitments (`Shamir.Feldman`), and bilinear pairings (`PairingGroupFamily.blsTypedROMScheme`),
together with its algebraic completeness, unconditional robustness / cross-coalition signature
uniqueness, and a **zero-loss static-corruption typed random-oracle EUF-CMA reduction** to
single-signer typed BLS (`PairingGroupFamily.blsTypedROMScheme`) and Coron's banked co-CDH
reduction (`PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le`).

## Remaining gaps vs. full Theorems 22.4–22.5 (tracked under #5684)

* **Typed fixed-group ROM without PPT efficiency certificate:** `threshBLSEufCmaGame` and
  `threshToSingleBLSForger` operate on typed group elements at a fixed parameter `d` (matching
  `PairingGroupFamily.blsTypedROMScheme`), with exact query-count tracking
  (`callBounded_threshToSingleBLSForger`) rather than word-level `IsOraclePPT` machine witnesses.
* **Trusted Feldman dealing:** key generation samples uniform `(α, r)` directly rather than
  executing a distributed key-generation protocol (`Threshold.DKG`).
* **Standalone game interface:** does not yet wrap `Threshold.Signature.Scheme` (which takes a
  fixed non-ROM signing interface) or model blaming / iterative elimination for invalid shares.
* **Per-message freshness:** queries `(i, m)` with `i ∉ I` log `m` as signed and forgeries require
  `m ∉ signed` (matching standard message-level EUF-CMA, not gap-secure per-party quota freshness
  `Attack Game 22.9`).

## Protocol overview

Groups are written additively as vector spaces over a field `F`. Given Shamir parameters
`params : Shamir.Params F Party` of threshold `t` (authorized coalitions satisfy `t + 1 ≤ S.card`),
a generator `g₁ : G₁`, a bilinear pairing `pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ`, and a Feldman commitment
vector `C : Fin (t + 1) → G₁`:

* Master public key is `C 0`; party `i`'s verification key is
  `Feldman.evalCommit C (params.point i)`.
* Partial signature on hash `h : G₀` with share `s_i : F` is `partialSign s_i h = s_i • h`.
* Partial and full verification (`verifyPartial`, `verifyFull`) check `pair σ g₁ = pair h vk`.
* Coalition aggregation (`aggregateSig`) combines partial signatures using
  `Shamir.Polynomial.lagrangeWeightAtZero`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.BLS.partialSign`,
  `Cslib.Crypto.Protocols.Threshold.BLS.verifyPartial`,
  `Cslib.Crypto.Protocols.Threshold.BLS.verifyFull`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig`: algebraic threshold BLS operations.
* `Cslib.Crypto.Protocols.Threshold.BLS.simPartialSig`: zero-error partial-signature simulator
  reconstructing party `i`'s partial signature from a full signature `σ_full = s • h` and scalar
  shares on `J` (`t ≤ J.card`).
* `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSForger`,
  `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSForger.CallBounded`,
  `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSHandler`,
  `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSEufCmaGame`,
  `Cslib.Crypto.Protocols.Threshold.BLS.threshToSingleBLSForger`: static-corruption typed ROM
  EUF-CMA game and zero-loss reduction to `PairingGroupFamily.blsTypedROMScheme`.

## Main results

* `Cslib.Crypto.Protocols.Threshold.BLS.verifyPartial_honest`,
  `Cslib.Crypto.Protocols.Threshold.BLS.partialSign_unique_of_verifyPartial`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_honest`: completeness and uniqueness of
  honest partial signatures.
* `Cslib.Crypto.Protocols.Threshold.BLS.verifyFull_aggregateSig_of_verifyPartial`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_eq_of_verifyPartial`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_eq_of_verifyPartial_two`: unconditional
  robustness and cross-coalition signature uniqueness for arbitrary commitment vectors `C`.
* `Cslib.Crypto.Protocols.Threshold.BLS.simPartialSig_eq_partialSign`: exact algebraic
  correctness of `simPartialSig`.
* `Cslib.Crypto.Protocols.Threshold.BLS.callBounded_threshToSingleBLSForger`: exact query-budget
  preservation (`Qs` signing queries, `Qs + Qro` hash queries).
* `Cslib.Crypto.Protocols.Threshold.BLS.threshBLSEufCmaGame_eq_single`: exact distribution
  equality between static `t`-threshold BLS EUF-CMA and single-signer typed BLS EUF-CMA.
* `Cslib.Crypto.Protocols.Threshold.BLS.succProbability_threshBLSEufCmaGame_le_coCdh`:
  quantitative Coron co-CDH bound `≤ 2.72 * (Qs + 1) * coCdhSuccProb` with zero threshold loss.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.5.1 (pp. 627–629, single-signer BLS) and Section 22.2 (pp. 937–938, threshold BLS).
* A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003, LNCS 2567, pp. 31–46.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.BLS

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing

/-! ### Algebraic threshold BLS core -/

section AlgebraicBLS

variable {F Party G₀ G₁ Gₜ : Type*} [Field F] [Fintype Party]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Threshold BLS partial signature of a party holding secret share `s_i` on hash point `h`. -/
@[expose] def partialSign (s_i : F) (h : G₀) : G₀ :=
  s_i • h

/-- Verification equation for a threshold BLS partial signature `σ_i` against per-party
verification key `vk_i`: `pair σ_i g₁ = pair h vk_i`. -/
@[expose] def verifyPartial (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (vk_i : G₁) (h σ_i : G₀) :
    Prop :=
  pair σ_i g₁ = pair h vk_i

/-- Verification equation for a full BLS signature `σ` against master public key `pk`:
`pair σ g₁ = pair h pk`. -/
@[expose] def verifyFull (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ pk : G₁) (h σ : G₀) : Prop :=
  pair σ g₁ = pair h pk

/-- Aggregate partial signatures `σ : S → G₀` of a coalition `S` into a full BLS signature via
Lagrange interpolation at `0` in the exponent (`Shamir.Polynomial.lagrangeWeightAtZero`). -/
@[expose] noncomputable def aggregateSig (params : Shamir.Params F Party)
    (S : Finset Party) (σ : S → G₀) : G₀ :=
  ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i • σ i

/-- Completeness: an honest party's partial signature verifies against its Feldman-derived public
verification key `Feldman.evalCommit (Feldman.commit params g₁ r s) (params.point i)`. -/
theorem verifyPartial_honest (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (r : Shamir.Randomness params) (s : F) (i : Party)
    (h : G₀) :
    verifyPartial pair g₁ (Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g₁ r s)
      (params.point i)) h (partialSign (Shamir.share params r s i) h) := by
  rw [verifyPartial, partialSign, Shamir.Feldman.evalCommit_commit, LinearMap.map_smul₂, map_smul]

/-- Partial signature uniqueness: under right-non-degeneracy of `pair` at `g₁`, if
`vk_i = s_i • g₁`, then `σ` passes `verifyPartial` iff `σ = s_i • h`. -/
theorem partialSign_unique_of_verifyPartial {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : ∀ σ : G₀, pair σ g₁ = 0 → σ = 0) {vk_i : G₁} {s_i : F} (hvk : vk_i = s_i • g₁)
    (h σ : G₀) :
    verifyPartial pair g₁ vk_i h σ ↔ σ = partialSign s_i h := by
  constructor
  · intro hver
    have hdiff : pair (σ - s_i • h) g₁ = 0 := by
      rw [map_sub, LinearMap.sub_apply, hver, hvk, map_smul, LinearMap.map_smul₂, sub_self]
    exact sub_eq_zero.mp (hpair _ hdiff)
  · rintro rfl
    rw [verifyPartial, partialSign, hvk, LinearMap.map_smul₂, map_smul]

/-- Aggregating honest partial signatures over any authorized coalition `S` yields `s • h`. -/
theorem aggregateSig_honest (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (s : F) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) :
    aggregateSig params S (fun i : S => partialSign (Shamir.share params r s i) h) = s • h := by
  have hrec : ∑ i : S,
      Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i *
        Shamir.share params r s i.val = s := by
    have h1 := Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero
      (fun j : S => params.point j.val) (fun i : S => Shamir.share params r s i.val)
    have h2 := Shamir.reconstruct_share_eq_secret params r s hS
    rw [Shamir.reconstruct] at h2
    calc ∑ i : S,
          Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i *
            Shamir.share params r s i.val
        = ∑ i : S, Shamir.share params r s i.val *
            Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = s := h1.symm.trans h2
  calc aggregateSig params S (fun i : S => partialSign (Shamir.share params r s i) h)
      = (∑ i : S,
          Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i *
            Shamir.share params r s i.val) • h := by
        rw [aggregateSig, Finset.sum_smul]
        exact Finset.sum_congr rfl fun _ _ => by rw [partialSign, smul_smul]
    _ = s • h := by rw [hrec]

/-- Unconditional algebraic robustness: for *any* commitment vector `C` (without assuming an honest
dealing) and any authorized coalition `S`, aggregating verified partial signatures always produces
a signature verifying under the master public key `C 0`. -/
theorem verifyFull_aggregateSig_of_verifyPartial
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (C : Fin (params.threshold + 1) → G₁) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) (σ : S → G₀)
    (hver : ∀ i : S, verifyPartial pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ i)) :
    verifyFull pair g₁ (C 0) h (aggregateSig params S σ) := by
  rw [verifyFull, aggregateSig, map_sum, LinearMap.sum_apply]
  calc ∑ i : S,
        pair (Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i • σ i) g₁
      = ∑ i : S,
          Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i •
            pair h (Shamir.Feldman.evalCommit C (params.point i.val)) :=
        Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul₂, hver i]
    _ = pair h (∑ i : S,
          Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i •
            Shamir.Feldman.evalCommit C (params.point i.val)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun _ _ => (map_smul ..).symm
    _ = pair h (C 0) := by
        rw [← Shamir.Feldman.commit_zero_eq_sum_lagrangeWeightAtZero_smul_evalCommit params C hS]

/-- Signature uniqueness: under right-non-degeneracy of `pair` at `g₁`, if `C 0 = s • g₁`, any
authorized coalition `S` with verified partial signatures aggregates to the unique BLS signature
`s • h`, independent of `S`. -/
theorem aggregateSig_eq_of_verifyPartial
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} (hpair : ∀ σ : G₀, pair σ g₁ = 0 → σ = 0)
    (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G₁)
    {s : F} (hC0 : C 0 = s • g₁) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) (σ : S → G₀)
    (hver : ∀ i : S, verifyPartial pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ i)) :
    aggregateSig params S σ = s • h :=
  (partialSign_unique_of_verifyPartial hpair hC0 h _).mp
    (verifyFull_aggregateSig_of_verifyPartial pair g₁ params C hS h σ hver)

/-- Cross-coalition signature uniqueness: under right-non-degeneracy, even without knowing the
discrete logarithm of `C 0`, any two authorized coalitions `S₁` and `S₂` with verified partial
signatures against the same commitment vector `C` aggregate to the same signature. -/
theorem aggregateSig_eq_of_verifyPartial_two
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} (hpair : ∀ σ : G₀, pair σ g₁ = 0 → σ = 0)
    (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G₁)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (h : G₀) (σ₁ : S₁ → G₀) (σ₂ : S₂ → G₀)
    (hver₁ : ∀ i : S₁, verifyPartial pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ₁ i))
    (hver₂ : ∀ i : S₂, verifyPartial pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ₂ i)) :
    aggregateSig params S₁ σ₁ = aggregateSig params S₂ σ₂ := by
  have h₁ := verifyFull_aggregateSig_of_verifyPartial pair g₁ params C hS₁ h σ₁ hver₁
  have h₂ := verifyFull_aggregateSig_of_verifyPartial pair g₁ params C hS₂ h σ₂ hver₂
  have hdiff : pair (aggregateSig params S₁ σ₁ - aggregateSig params S₂ σ₂) g₁ = 0 := by
    rw [map_sub, LinearMap.sub_apply, h₁, h₂, sub_self]
  exact sub_eq_zero.mp (hpair _ hdiff)

/-! ### Zero-error partial-signature simulator -/

/-- Zero-error partial-signature simulator: given a full signature `σ_full = s • h` and scalar
shares `σ_J : J → F` on a set `J` of parties, reconstruct party `i`'s partial signature using the
Lagrange basis on `J ∪ {0}`:
`L_0(x_i) • σ_full + ∑_{l ∈ J} L_l(x_i) • (σ_J l • h)`. -/
@[expose] noncomputable def simPartialSig [DecidableEq Party] (params : Shamir.Params F Party)
    (J : Finset Party) (h σ_full : G₀) (σ_J : J → F) (i : Party) : G₀ :=
  (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).eval (params.point i) • σ_full +
    ∑ l : J,
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l.val)).eval
        (params.point i) • (σ_J l • h)

/-- Exact simulation identity: whenever `params.threshold ≤ J.card`, `simPartialSig` fed `s • h`
and the honest Shamir shares on `J` equals party `i`'s honest partial signature
`(Shamir.share params r s i) • h` for every party `i : Party`. -/
theorem simPartialSig_eq_partialSign [DecidableEq Party] (params : Shamir.Params F Party)
    {J : Finset Party} (hJ : params.threshold ≤ J.card) (h : G₀)
    (r : Shamir.Randomness params) (s : F) (i : Party) :
    simPartialSig params J h (s • h) (fun l : J => Shamir.share params r s l.val) i =
      partialSign (Shamir.share params r s i) h := by
  rw [partialSign, Shamir.share_smul_eq_eval_basis_smul_add_sum params r s hJ i h, simPartialSig]
  congr 1
  exact Finset.sum_attach J fun l =>
    (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some l)).eval (params.point i) •
      (Shamir.share params r s l • h)

end AlgebraicBLS

/-! ### Zero-loss static `t`-threshold typed ROM EUF-CMA reduction -/

section ThresholdEUFCMA

open scoped NNReal

variable (P : PairingGroupFamily) (d : P.G₀.Desc)
  {Party : Type} [Fintype Party] [DecidableEq Party]
  (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (I : Finset Party)

/-- Static-corruption threshold BLS forger in the typed random-oracle model: given explicit coins,
the Feldman commitment vector `C`, and the corrupted coalition's shares `s|_I`, it makes adaptive
partial-signing queries `(i, m)` and random-oracle hash queries `q`, then outputs a candidate full
forgery `(msg, sig)` (intermediate step; tracked under #5684). -/
structure ThreshBLSForger where
  /-- The forger's private randomness type. -/
  Coins : Type
  /-- Distribution over the forger's private coins. -/
  coins : PMF Coins
  /-- Adaptive forging program with partial-signing channel `.inl (i, m)` and hash channel
  `.inr q`. -/
  forge :
    (Fin (params.threshold + 1) → P.G₁.Carrier d) × (I → ZMod (P.G₀.order d)) →
    Coins →
    OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) (List Bool × P.G₀.Carrier d)

variable {P d params I} in
/-- Call budget for a `ThreshBLSForger`: at most `signs` partial-signing queries and at most
`hashes` random-oracle hash queries along every execution path. -/
@[expose] def ThreshBLSForger.CallBounded (A : ThreshBLSForger P d params I)
    (signs hashes : ℕ) : Prop :=
  ∀ view coins,
    IsCostBounded ROMSignature.signingCost (A.forge view coins) signs ∧
    IsCostBounded ROMSignature.hashCost (A.forge view coins) hashes

/-- Oracle handler for `threshBLSEufCmaGame` with secret `α` and Shamir tail randomness `r`. Hash
queries consult the shared lazy random oracle; partial-signing queries `(i, m)` return
`(share params r α i) • H(m)`, logging `m` whenever `i ∉ I`. -/
@[expose] noncomputable def threshBLSHandler [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params) :
    (q : (Party × List Bool) ⊕ List Bool) →
      StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool)) PMF
        (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl (i, m) => fun state => do
      let res ← (ROMSignature.oracle (P.G₀.Carrier d) m).run state.1
      let signed' := if i ∈ I then state.2 else m :: state.2
      return (partialSign (Shamir.share params r α i) res.1, (res.2, signed'))
  | .inr q => fun state => do
      let res ← (ROMSignature.oracle (P.G₀.Carrier d) q).run state.1
      return (res.1, (res.2, state.2))

/-- **Intermediate step** (tracked under #5684): static-corruption typed fixed-group ROM EUF-CMA
game for threshold BLS over `P` at parameters `d`. Samples a uniform master secret `α` and Shamir
tail randomness `r`, publishes the Feldman commitment vector `C` (`C 0 = α • g₁`) together with
the corrupted shares `s|_I`, runs `A` with adaptive partial-signing and random-oracle queries, and
accepts iff `A`'s output `(msg, sig)` verifies under `C 0` on the shared random oracle and `msg`
was never queried to an honest partial signer (`i ∉ I`). -/
@[expose] noncomputable def threshBLSEufCmaGame [Fintype (P.G₀.Carrier d)]
    (A : ThreshBLSForger P d params I) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let r ← PMF.uniformOfFintype (Shamir.Randomness params)
  let view := (Shamir.Feldman.commit params (P.G₁.generator d) r α,
    fun i : I => Shamir.share params r α i.val)
  let c ← A.coins
  let forged ← (interpret (threshBLSHandler P d params I α r) (A.forge view c)).run ([], [])
  let ⟨⟨msg, sig⟩, cache, signed⟩ := forged
  let verified ← (interpret (ROMSignature.oracle (P.G₀.Carrier d))
    ((P.blsTypedROMScheme d).verify (view.1 0) msg sig)).run cache
  return (verified.1 && !(signed.contains msg))

omit [DecidableEq Party] in
private noncomputable def extendCoalition (hI : I.card ≤ params.threshold) : Finset Party :=
  Classical.choose (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))

omit [DecidableEq Party] in
private theorem subset_extendCoalition (hI : I.card ≤ params.threshold) :
    I ⊆ extendCoalition P d params I hI :=
  (Classical.choose_spec
    (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))).1

omit [DecidableEq Party] in
private theorem card_extendCoalition (hI : I.card ≤ params.threshold) :
    (extendCoalition P d params I hI).card = params.threshold :=
  (Classical.choose_spec
    (Finset.exists_superset_card_eq hI (le_of_lt params.threshold_lt_card))).2

omit [DecidableEq Party] in
private theorem share_restrict_bijective {J : Finset Party} (hJ : J.card = params.threshold)
    (α : ZMod (P.G₀.order d)) :
    Function.Bijective (fun (r : Shamir.Randomness params) (l : J) =>
      Shamir.share params r α l.val) := by
  classical
  have hsurj : Function.Surjective (fun (r : Shamir.Randomness params) (l : J) =>
      Shamir.share params r α l.val) := fun σ =>
    ⟨Shamir.interpCoeffs params J hJ.le α σ,
      funext (Shamir.share_interpCoeffs params J hJ.le α σ)⟩
  have hcard : Fintype.card (Shamir.Randomness params) =
      Fintype.card (J → ZMod (P.G₀.order d)) := by
    simp [Shamir.Randomness, hJ]
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩

private noncomputable def simCommitOfShares (J : Finset Party) (pk : P.G₁.Carrier d)
    (σ_J : J → ZMod (P.G₀.order d)) : Fin (params.threshold + 1) → P.G₁.Carrier d :=
  DKG.interpCoeffCommit params J pk fun i =>
    if hi : i ∈ J then σ_J ⟨i, hi⟩ • P.G₁.generator d else 0

private theorem simCommitOfShares_eq_commit {J : Finset Party} (hJ : params.threshold ≤ J.card)
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params) :
    simCommitOfShares P d params J (α • P.G₁.generator d)
        (fun l : J => Shamir.share params r α l.val) =
      Shamir.Feldman.commit params (P.G₁.generator d) r α := by
  funext k
  have hcongr :
      simCommitOfShares P d params J (α • P.G₁.generator d)
          (fun l : J => Shamir.share params r α l.val) k =
        DKG.interpCoeffCommit params J (α • P.G₁.generator d)
          (fun i => Shamir.share params r α i • P.G₁.generator d) k := by
    unfold simCommitOfShares DKG.interpCoeffCommit
    congr 1
    exact Finset.sum_congr rfl fun l hl => by simp [hl]
  rw [hcongr]
  exact DKG.interpCoeffCommit_eq_coeff_smul params hJ (P.G₁.generator d) α r k

private noncomputable def simOracleMorphism (J : Finset Party) (hIJ : I ⊆ J)
    (σ_J : J → ZMod (P.G₀.order d)) :
    (q : (Party × List Bool) ⊕ List Bool) →
      OracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d))
        (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl (i, m) =>
      if hi : i ∈ I then do
        let h ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
        return partialSign (σ_J ⟨i, hIJ hi⟩) h
      else do
        let σ_full ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl m)
        let h ← OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
        return simPartialSig params J h σ_full σ_J i
  | .inr q =>
      OracleComp.query (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr q)

/-- **Intermediate step** (tracked under #5684): zero-loss reduction from static `t`-threshold
typed ROM BLS to single-signer `PairingGroupFamily.blsTypedROMScheme`. Extends `I` to a subset
`J` of size `params.threshold`, samples uniform shares `σ_J : J → ZMod q`, interpolates the
simulated Feldman commitments via `DKG.interpCoeffCommit` from the challenge public key `pk`, and
simulates every honest partial-signing query `(i, m)` via `simPartialSig` using one call to the
single-signer BLS signing oracle on `m`. Its query budget and exact game equivalence are given by
`callBounded_threshToSingleBLSForger` and `threshBLSEufCmaGame_eq_single`. -/
noncomputable def threshToSingleBLSForger (hI : I.card ≤ params.threshold)
    (A : ThreshBLSForger P d params I) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins × (extendCoalition P d params I hI → ZMod (P.G₀.order d))
  coins := A.coins.bind fun c =>
    (PMF.uniformOfFintype (extendCoalition P d params I hI → ZMod (P.G₀.order d))).map fun σ_J =>
      (c, σ_J)
  forge pk coins :=
    let J := extendCoalition P d params I hI
    let hIJ := subset_extendCoalition P d params I hI
    let C := simCommitOfShares P d params J pk coins.2
    let view := (C, fun i : I => coins.2 ⟨i.val, hIJ i.property⟩)
    interpret (simOracleMorphism P d params I J hIJ coins.2) (A.forge view coins.1)

private theorem isCostBounded_interpret_simOracleMorphism
    (J : Finset Party) (hIJ : I ⊆ J) (σ_J : J → ZMod (P.G₀.order d))
    (costIn : ((Party × List Bool) ⊕ List Bool) → ℕ)
    (costOut : (List Bool ⊕ List Bool) → ℕ)
    (hstep : ∀ q, IsCostBounded costOut
      (simOracleMorphism P d params I J hIJ σ_J q) (costIn q))
    {α : Type} (prog : OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) α) {Q : ℕ}
    (hb : IsCostBounded costIn prog Q) :
    IsCostBounded costOut
      (interpret (simOracleMorphism P d params I J hIJ σ_J) prog) Q := by
  induction hb with
  | pure a n => simpa only [interpret_pure] using IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
    rw [interpret_bind, interpret_query]
    exact ((hstep q).bind ih).mono (Nat.add_comm _ _ |>.le)

/-- `threshToSingleBLSForger` preserves the exact signing-query budget `Qs` and uses at most
`Qs + Qro` random-oracle hash queries. -/
theorem callBounded_threshToSingleBLSForger (hI : I.card ≤ params.threshold)
    {A : ThreshBLSForger P d params I} {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (threshToSingleBLSForger P d params I hI A).CallBounded Qs (Qs + Qro) := by
  intro pk coins
  let S := ROMSignature.ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d)
  let J := extendCoalition P d params I hI
  let hIJ := subset_extendCoalition P d params I hI
  let view := (simCommitOfShares P d params J pk coins.2,
    fun i : I => coins.2 ⟨i.val, hIJ i.property⟩)
  have ⟨hs, hh⟩ := hA view coins.1
  have htot : IsQueryBounded (A.forge view coins.1) (Qs + Qro) :=
    (hs.add hh).of_le fun q => by cases q <;> simp [ROMSignature.signingCost, ROMSignature.hashCost]
  refine ⟨isCostBounded_interpret_simOracleMorphism P d params I J hIJ coins.2
      ROMSignature.signingCost ROMSignature.signingCost (fun q => ?_) _ hs,
    isCostBounded_interpret_simOracleMorphism P d params I J hIJ coins.2
      (fun _ => 1) ROMSignature.hashCost (fun q => ?_) _ htot⟩
  · cases q with
    | inl im =>
      rcases im with ⟨i, m⟩
      simp only [ROMSignature.signingCost, simOracleMorphism]
      split_ifs with hi
      · exact ((IsCostBounded.query (spec := S) (.inr m)).bind fun _ =>
          IsCostBounded.pure _ 1).mono (by simp [ROMSignature.signingCost])
      · exact ((IsCostBounded.query (spec := S) (.inl m)).bind fun _ =>
          (IsCostBounded.query (spec := S) (.inr m)).bind fun _ =>
            IsCostBounded.pure _ 0).mono (by simp [ROMSignature.signingCost])
    | inr x =>
      exact (IsCostBounded.query (spec := S) (.inr x)).mono (by simp [ROMSignature.signingCost])
  · cases q with
    | inl im =>
      rcases im with ⟨i, m⟩
      simp only [simOracleMorphism]
      split_ifs with hi
      · exact ((IsCostBounded.query (spec := S) (.inr m)).bind fun _ =>
          IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])
      · exact ((IsCostBounded.query (spec := S) (.inl m)).bind fun _ =>
          (IsCostBounded.query (spec := S) (.inr m)).bind fun _ =>
            IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])
    | inr x =>
      exact (IsCostBounded.query (spec := S) (.inr x)).mono (by simp [ROMSignature.hashCost])

private theorem run_interpret_simOracleMorphism_query [Fintype (P.G₀.Carrier d)]
    (J : Finset Party) (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card)
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params)
    (q : (Party × List Bool) ⊕ List Bool)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (simOracleMorphism P d params I J hIJ
          (fun l : J => Shamir.share params r α l.val) q)).run st =
      (threshBLSHandler P d params I α r q).run st := by
  cases q with
  | inl im =>
    rcases im with ⟨i, m⟩
    simp only [simOracleMorphism, threshBLSHandler]
    split_ifs with hi
    · simp only [interpret_bind, interpret_query, interpret_pure, StateT.run_bind, StateT.run_pure,
        ROMSignature.handler]
      dsimp only [StateT.run]
      simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
    · simp only [interpret_bind, interpret_query, interpret_pure, StateT.run_bind, StateT.run_pure,
        ROMSignature.handler, PairingGroupFamily.blsTypedROMScheme, interpret_map, StateT.run_map]
      dsimp only [StateT.run]
      simp only [Bind.bind, Pure.pure, Functor.map, Function.comp_apply,
        PMF.bind_bind, PMF.pure_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hval, cache'⟩ hres => ?_
      have hhit := ROMSignature.run_oracle_of_lookup_eq_some
        ((@RandomOracle.mem_support_memoize_lookup (List Bool) (P.G₀.Carrier d)
          instBEqOfDecidableEq _ _ m _ _ _ hres).1)
      change ((ROMSignature.oracle (P.G₀.Carrier d) m).run cache').bind _ = _
      rw [hhit, PMF.pure_bind]
      congr 1
      exact Prod.ext (simPartialSig_eq_partialSign params hJ hval r α i) rfl
  | inr x =>
    simp only [simOracleMorphism, threshBLSHandler, interpret_query, ROMSignature.handler]
    rfl

private theorem run_interpret_simOracleMorphism [Fintype (P.G₀.Carrier d)]
    (J : Finset Party) (hIJ : I ⊆ J) (hJ : params.threshold ≤ J.card)
    (α : ZMod (P.G₀.order d)) (r : Shamir.Randomness params)
    {γ : Type} (prog : OracleComp (ROMSignature.ForgerSpec (Party × List Bool) (List Bool)
      (P.G₀.Carrier d) (P.G₀.Carrier d)) γ)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (interpret (simOracleMorphism P d params I J hIJ
          (fun l : J => Shamir.share params r α l.val)) prog)).run st =
      (interpret (threshBLSHandler P d params I α r) prog).run st := by
  induction prog generalizing st with
  | pure a => rfl
  | liftBind q cont ih =>
    change (interpret (ROMSignature.handler (P.blsTypedROMScheme d) α)
        (interpret (simOracleMorphism P d params I J hIJ
          (fun l : J => Shamir.share params r α l.val))
          (OracleComp.query q >>= cont))).run st =
      (interpret (threshBLSHandler P d params I α r) (OracleComp.query q >>= cont)).run st
    simp only [interpret_bind, interpret_query, StateT.run_bind,
      run_interpret_simOracleMorphism_query P d params I J hIJ hJ α r q st]
    exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun res _ => ih res.1 res.2

/-- **Intermediate step** (tracked under #5684): exact distribution equality between the static
`t`-threshold typed ROM BLS EUF-CMA game and the single-signer typed BLS EUF-CMA game against
`threshToSingleBLSForger` (zero reduction loss). -/
theorem threshBLSEufCmaGame_eq_single [Fintype (P.G₀.Carrier d)]
    (hI : I.card ≤ params.threshold) (A : ThreshBLSForger P d params I) :
    threshBLSEufCmaGame P d params I A =
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d)
        (threshToSingleBLSForger P d params I hI A) := by
  let J := extendCoalition P d params I hI
  have hIJ : I ⊆ J := subset_extendCoalition P d params I hI
  have hJcard : J.card = params.threshold := card_extendCoalition P d params I hI
  unfold threshBLSEufCmaGame ROMSignature.eufCmaGame threshToSingleBLSForger
  simp only [PairingGroupFamily.blsTypedROMScheme, Bind.bind, Pure.pure, pmf_norm]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (Shamir.Randomness params)) A.coins]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  let equiv := Equiv.ofBijective _ (share_restrict_bijective P d params hJcard α)
  symm
  relabel_uniform equiv with r
  have hC : simCommitOfShares P d params (extendCoalition P d params I hI)
      (α • P.G₁.generator d) (equiv r) =
      Shamir.Feldman.commit params (P.G₁.generator d) r α :=
    simCommitOfShares_eq_commit P d params hJcard.ge α r
  have hrun := run_interpret_simOracleMorphism P d params I J hIJ hJcard.ge α r
    (A.forge (Shamir.Feldman.commit params (P.G₁.generator d) r α,
      fun i : I => Shamir.share params r α i.val) c) ([], [])
  rw [Shamir.Feldman.commit_zero, hC]
  congr 1
  · exact hrun.symm
  · funext ⟨⟨msg, sig⟩, cache, signed⟩
    congr 1
    funext verified
    by_cases hm : msg ∈ signed <;> simp [List.contains_eq_mem, hm]

/-- **Intermediate step** (tracked under #5684; typed fixed-group ROM bound without word-level PPT
efficiency certificate): for any `ThreshBLSForger` making at most `Qs` partial-signing queries and
`Qro` hash queries against `|I| ≤ params.threshold` corrupted parties, its forging probability is
at most `2.72 * (Qs + 1)` times the co-CDH success probability of Coron's banked reduction
`PairingGroupFamily.blsBankedReduction`, with zero additional threshold loss. -/
theorem succProbability_threshBLSEufCmaGame_le_coCdh [Fintype (P.G₀.Carrier d)]
    (hI : I.card ≤ params.threshold) (A : ThreshBLSForger P d params I)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (threshBLSEufCmaGame P d params I A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (threshToSingleBLSForger P d params I hI A)
          (Qs + (Qs + Qro) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  rw [threshBLSEufCmaGame_eq_single P d params I hI A]
  exact P.succProbability_eufCmaGame_blsTypedROMScheme_le d
    (threshToSingleBLSForger P d params I hI A)
    (callBounded_threshToSingleBLSForger P d params I hI hA)

end ThresholdEUFCMA

end Cslib.Crypto.Protocols.Threshold.BLS
