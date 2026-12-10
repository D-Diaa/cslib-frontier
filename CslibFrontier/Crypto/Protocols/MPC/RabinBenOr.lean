/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Protocols.MPC.BGW
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rabin–Ben-Or '89 Information-Checking, Check-Vector VSS, and Honest-Majority MPC (`t < n / 2`)

This module formalizes the core primitives and security theorems of Rabin and Ben-Or (STOC '89)
[RabinBenOr1989] for unconditional active security under an honest majority ($2t + 1 \le n$,
i.e., $t < n / 2$), strictly breaking the Ben-Or–Goldwasser–Wigderson (BGW '88)
[BenOrGoldwasserWigderson1988] $3t + 1 \le n$ active barrier:

1. **Information-Checking Protocol (ICP):**
   - Given a secret $s \in F$, the dealer samples a uniform mask $y \leftarrow F$ and a **nonzero**
     check multiplier $b \leftarrow F^\times$, delivering $(s, y)$ to the intermediary and
     $(b, s + b \cdot y)$ to the receiver (`icpGen`, `icpVerify`).
   - Sampling $b \in F^\times$ rather than all of $F$ is essential: it guarantees **exact**
     uniformity of $(b, s + b \cdot y)$ on $F^\times \times F$ with zero $1/|F|$ leakage
     (`icp_checkVec_uniform`, `icp_perfect_privacy`), while any adaptive forgery $(s', y')$ with
     $s' \ne s$ passes with probability at most $1 / (|F| - 1)$ (`icp_sound_le`).

2. **Check-Vector Verifiable Secret Sharing (RB89 VSS, $2t + 1 \le n$):**
   - The dealer shares $s$ via degree-$t$ Shamir sharing (`Shamir.share`) [Shamir1979] and
     authenticates each party $i$'s share to every verifier $j$ with an independent ICP instance
     (`rb89VSSShare`).
   - During reconstruction (`rb89VSSOpenBroadcastSteps`, `rb89VSSReconstruct`), each party
     broadcasts its share and masks via `broadcastSteps`; a party is accepted if at least
     $t + 1$ verifiers accept.
   - Under $2t + 1 \le n$ and $|C| \le t$, every honest party is always accepted despite arbitrary
     malicious votes (`rb89VSS_honest_always_accepted`), reconstruction recovers the exact secret
     $s$ except with probability at most $t(n - t) / (|F| - 1)$ (`rb89VSS_reconstruct_sound_le`),
     and the full coalition view is exactly independent of $s$ (`rb89VSS_view_eq_sim`,
     `rb89VSS_privacy`).

3. **Active Honest-Majority Multiplication Gate (`t < n / 2`):**
   - Combines `BGW.bgwDegreeReduceShare` with RB89 Check-Vector VSS re-sharing and a single
     nonzero challenge $e \leftarrow F^\times$ product-consistency check (`rb89HonestMajorityMul`).
   - Honest executions always accept and output $a \cdot b$ (`rb89_honestMajority_mul_complete`),
     while against any active coalition $|C| \le t$ with $2t + 1 \le n$ the probability of
     accepting a wrong product is at most $(3 t (n - t) + 1) / (|F| - 1) \le n^2 / (|F| - 1)$
     (`rb89_honestMajority_mul_sound_le`, `rb89_honestMajority_mul_sound_le_sq`).

## Scope

- **Relation to `CslibFrontier/Crypto/Protocols/MPC/ICSignature.lean`:**
  `Cslib.Crypto.Protocols.MPC.ICSignature` formalizes standalone three-party `(D, I, R)`
  information-checking signature and batch games in `ProbComp` specifically over prime fields
  `ZMod q`. This module defines `icpGen` and `icpVerify` directly in `PMF` over an arbitrary
  finite field `[Field F] [Fintype F]` so that ICP composes cleanly with `Shamir.Params F (Fin n)`
  and `BGW.bgwDegreeReduceShare` without restricting RB89 VSS or multiplication to prime fields.
- **Non-rushing corrupt openings:** in `RB89VSSAdversary`, corrupt broadcast values
  `(forgeShare, forgeMasks)` depend only on coalition `C`'s sharing-phase view
  `RB89VSSCoalitionView` rather than on honest parties' reconstruction-phase broadcasts, while
  corrupt verification votes `forgeVotes` still depend adaptively on all broadcast openings.
  Likewise, in `RB89MulAdversary`, `corruptProdShare` and `corruptBlindProd` are committed before
  sampling `e`, and the adaptive VSS reconstruction adversaries (`advZ`, `advDelta`, `advOut`)
  depend on the prior public scalar outputs `(e, z, delta)` rather than the internal Shamir/ICP
  opening views of earlier VSS instances.
- **Fresh-ICP re-authentication in multiplication:** `rb89HonestMajorityMul` opens the challenge
  linear combinations `z = m + e * a` and `Δ = w' + e * D' - z * b` through fresh `rb89VSSAuthRun`
  authentications of those degree-`t` Shamir sharings rather than combining check vectors
  homomorphically.

## Main definitions

- `Cslib.Crypto.Protocols.MPC.icpGen`, `Cslib.Crypto.Protocols.MPC.icpVerify`:
  Information-Checking Protocol generation and verification with $b \in F^\times$.
- `Cslib.Crypto.Protocols.MPC.rb89VSSShare`,
  `Cslib.Crypto.Protocols.MPC.rb89VSSReconstruct`,
  `Cslib.Crypto.Protocols.MPC.rb89VSSOpenBroadcastSteps`:
  RB89 Check-Vector VSS sharing, synchronous broadcast opening, and threshold-$t+1$ reconstruction.
- `Cslib.Crypto.Protocols.MPC.rb89HonestMajorityMul`:
  active honest-majority multiplication gate combining `BGW.bgwDegreeReduceShare` with RB89 VSS.

## Main results

- `icp_complete`, `icp_perfect_privacy`, `icp_sound_le`: completeness, exact privacy, and
  $1 / (|F| - 1)$ soundness of ICP.
- `rb89VSS_honest_always_accepted`, `rb89VSS_reconstruct_sound_le`, `rb89VSS_privacy`:
  completeness, $t(n - t) / (|F| - 1)$ soundness, and exact $t$-privacy of RB89 VSS.
- `rb89_honestMajority_mul_complete`, `rb89_honestMajority_mul_sound_le`,
  `rb89_honestMajority_mul_sound_le_sq`: completeness and $O(n^2 / (|F| - 1))$ active soundness
  of honest-majority multiplication.

## References

- T. Rabin and M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest
  Majority*, Proc. 21st Annual ACM Symposium on Theory of Computing (STOC '89), pp. 73–85, 1989,
  `doi:10.1145/73007.73014`, `[RabinBenOr1989]` (cited at paper level from verified bibliographic
  metadata; the ACM full-text PDF was not locally inspected).
- M. Ben-Or, S. Goldwasser, and A. Wigderson, *Completeness Theorems for Non-Cryptographic
  Fault-Tolerant Distributed Computation*, Proc. 20th Annual ACM Symposium on Theory of Computing
  (STOC '88), pp. 1–10, 1988, `doi:10.1145/62212.62213`, `[BenOrGoldwasserWigderson1988]`.
- A. Shamir, *How to Share a Secret*, Communications of the ACM 22(11), pp. 612–613, 1979,
  `doi:10.1145/359168.359176`, `[Shamir1979]`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Crypto.Protocols.MPC.BGW
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped ENNReal

/-! ### 1. Finite-Field Unit Cardinality and Counting Helpers -/

section Helpers

private lemma one_lt_card_field {F : Type*} [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩

private lemma card_units_real {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := by
  have h : Fintype.card Fˣ = Fintype.card F - 1 := by
    have := Fintype.card_units (α := F)
    omega
  rw [h, Nat.cast_sub (le_of_lt (one_lt_card_field (F := F))), Nat.cast_one]

private lemma card_field_sub_one_pos {F : Type*} [Field F] [Fintype F] :
    (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
  cast_linarith [one_lt_card_field (F := F)]

private lemma linear_eq_subsingleton {F : Type*} [Field F] (s s' y y' : F) (hne : s' ≠ s) :
    ({b : Fˣ | s + (b : F) * y = s' + (b : F) * y'} : Set Fˣ).Subsingleton := by
  intro b₁ h1 b₂ h2
  dsimp only [Set.mem_ofPred_eq] at h1 h2
  have hy : y ≠ y' := by
    intro heq
    rw [heq] at h1
    exact hne (add_right_cancel h1).symm
  have hsub : ((b₁ : F) - (b₂ : F)) * (y - y') = 0 := by
    linear_combination h1 - h2
  exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hy)))

private lemma affine_root_subsingleton {F : Type*} [Field F] (a c : F) (hc : c ≠ 0) :
    ({e : Fˣ | a + (e : F) * c = 0} : Set Fˣ).Subsingleton := by
  intro e₁ h1 e₂ h2
  dsimp only [Set.mem_ofPred_eq] at h1 h2
  have hsub : ((e₁ : F) - (e₂ : F)) * c = 0 := by linear_combination h1 - h2
  exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hc))

private lemma toOuterMeasure_uniformUnits_le_inv {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (E : Set Fˣ) (hsub : E.Subsingleton) :
    ((PMF.uniformOfFintype Fˣ).toOuterMeasure E).toReal ≤
      (1 : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  classical
  have hcard : ((Finset.univ : Finset Fˣ).filter (· ∈ E)).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      hsub (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal, card_units_real]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard)
    (le_of_lt (card_field_sub_one_pos (F := F)))

private lemma bind_map_uniformUnits_toReal_le_inv
    {Ω α F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (μ : PMF Ω) (f : Ω → Fˣ → α) (E : Set α)
    (hsub : ∀ ω, ((f ω) ⁻¹' E).Subsingleton) :
    ((μ.bind fun ω => (PMF.uniformOfFintype Fˣ).map (f ω)).toOuterMeasure E).toReal ≤
      (1 : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((Fintype.card F : ℝ) - 1) :=
    div_nonneg zero_le_one (le_of_lt (card_field_sub_one_pos (F := F)))
  have hbound :
      (μ.bind fun ω => (PMF.uniformOfFintype Fˣ).map (f ω)).toOuterMeasure E ≤
        ENNReal.ofReal ((1 : ℝ) / ((Fintype.card F : ℝ) - 1)) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun ω => ?_
    rw [PMF.toOuterMeasure_map_apply]
    ennreal_to_real
    exact toOuterMeasure_uniformUnits_le_inv _ (hsub ω)
  ennreal_to_real using hbound

private lemma mul_sub_le_threshold {c t n : ℕ} (hct : c ≤ t) (h2t : 2 * t + 1 ≤ n) :
    c * (n - c) ≤ t * (n - t) := by
  zify [show c ≤ n by omega, show t ≤ n by omega]
  nlinarith

private lemma three_mul_threshold_add_one_le_sq {t n : ℕ} (h2t : 2 * t + 1 ≤ n) :
    3 * (t * (n - t)) + 1 ≤ n ^ 2 := by
  zify [show t ≤ n by omega]
  have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
  rcases eq_or_lt_of_le hn1 with h1 | h2
  · have ht0 : (t : ℤ) = 0 := by omega
    rw [ht0, ← h1]
    norm_num
  · nlinarith

end Helpers

/-! ### 2. Information-Checking Protocol (ICP) -/

section ICP

/-- Dealer generation for the Rabin–Ben-Or '89 Information-Checking Protocol (ICP): given secret
`s : F`, samples `y ← uniform F` and a **nonzero** check-vector multiplier `b ← uniform Fˣ`,
returning the intermediary opening `(s, y)` and the receiver check vector `(b, s + b * y)`. -/
@[expose] noncomputable def icpGen {F : Type*} [Field F] [Fintype F] [DecidableEq F] (s : F) :
    PMF ((F × F) × (Fˣ × F)) :=
  (PMF.uniformOfFintype (F × Fˣ)).map fun p => ((s, p.1), (p.2, s + (p.2 : F) * p.1))

/-- Receiver verification predicate for ICP: accepts opening `(s', y')` against check vector
`(b, c)` iff `c = s' + (b : F) * y'`. -/
@[expose] def icpVerify {F : Type*} [Field F] [DecidableEq F]
    (check : Fˣ × F) (opening : F × F) : Bool :=
  decide (check.2 = opening.1 + (check.1 : F) * opening.2)

/-- Deterministic completeness of `icpVerify` on honest ICP pairs. -/
@[simp] theorem icpVerify_honest {F : Type*} [Field F] [DecidableEq F]
    (s y : F) (b : Fˣ) :
    icpVerify (b, s + (b : F) * y) (s, y) = true := by
  simp [icpVerify]

/-- **ICP Completeness**: every pair `(opening, check)` generated by `icpGen s` passes
`icpVerify`. -/
theorem icp_complete {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s : F) {p : (F × F) × (Fˣ × F)} (hp : p ∈ (icpGen s).support) :
    icpVerify p.2 p.1 = true := by
  rw [icpGen, PMF.mem_support_map_iff] at hp
  obtain ⟨⟨y, b⟩, _, rfl⟩ := hp
  exact icpVerify_honest s y b

/-- Equivalence witnessing that for fixed `s : F`, `(y, b) ↦ (b, s + b * y)` is a bijection
`F × Fˣ ≃ Fˣ × F`. Sampling `b ∈ Fˣ` (nonzero) is essential for invertibility. -/
private def icpCheckEquiv {F : Type*} [Field F] (s : F) : F × Fˣ ≃ Fˣ × F where
  toFun p := (p.2, s + (p.2 : F) * p.1)
  invFun q := (((q.1⁻¹ : Fˣ) : F) * (q.2 - s), q.1)
  left_inv p := by
    ext
    · simp
    · rfl
  right_inv q := by
    ext
    · rfl
    · simp

/-- The receiver's check vector `(b, s + b * y)` is **exactly uniform** on `Fˣ × F` for every
secret `s : F` (zero `1 / |F|` leakage). -/
theorem icp_checkVec_uniform {F : Type*} [Field F] [Fintype F] [DecidableEq F] (s : F) :
    (icpGen s).map Prod.snd = PMF.uniformOfFintype (Fˣ × F) := by
  rw [icpGen, PMF.map_comp]
  exact PMF.uniformOfFintype_map_equiv (icpCheckEquiv s)

/-- **ICP Perfect Privacy**: the receiver's check-vector distribution is completely independent
of the secret `s`. -/
theorem icp_perfect_privacy {F : Type*} [Field F] [Fintype F] [DecidableEq F] (s₁ s₂ : F) :
    (icpGen s₁).map Prod.snd = (icpGen s₂).map Prod.snd := by
  rw [icp_checkVec_uniform, icp_checkVec_uniform]

/-- **ICP Soundness**: any adaptive intermediary forgery `forge : F × F → F × F` (seeing `(s, y)`)
that outputs a forged secret `s' ≠ s` passes receiver verification with probability at most
`1 / (Fintype.card F - 1)`. -/
theorem icp_sound_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s : F) (forge : F × F → F × F) :
    ((icpGen s).toOuterMeasure
      {p | (forge p.1).1 ≠ s ∧ icpVerify p.2 (forge p.1) = true}).toReal ≤
      (1 : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have hgen :
      icpGen s = (PMF.uniformOfFintype F).bind fun y =>
        (PMF.uniformOfFintype Fˣ).map fun b : Fˣ => ((s, y), (b, s + (b : F) * y)) := by
    rw [icpGen, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype F)) (funext fun y => ?_)
    rw [PMF.map_comp]
    rfl
  rw [hgen]
  refine bind_map_uniformUnits_toReal_le_inv (PMF.uniformOfFintype F)
    (fun y (b : Fˣ) => ((s, y), (b, s + (b : F) * y))) _ fun y => ?_
  by_cases hne : (forge (s, y)).1 ≠ s
  · refine (linear_eq_subsingleton s (forge (s, y)).1 y (forge (s, y)).2 hne).anti ?_
    intro b hb
    simpa [icpVerify] using hb.2
  · intro b hb
    exact (hne hb.1).elim

end ICP

/-! ### 3. RB89 Check-Vector Verifiable Secret Sharing (`t < n / 2`) -/

section RB89VSS

/-- Complete dealer-generated state of an `n`-party RB89 Check-Vector VSS instance:
each party `i` holds Shamir share `shares i` and ICP masks `masks i j` (for verifier `j`),
while each verifier `j` holds check vector `checks i j` authenticating party `i`'s share. -/
structure RB89VSSState (F : Type*) [Field F] (n : ℕ) where
  /-- Party `i`'s Shamir share. -/
  shares : Fin n → F
  /-- Party `i`'s ICP mask `masks i j` for verifier `j`. -/
  masks : Fin n → Fin n → F
  /-- Verifier `j`'s ICP check vector `checks i j` for party `i`. -/
  checks : Fin n → Fin n → Fˣ × F

/-- Coalition view of a static corrupt set `C ⊆ Fin n` after the RB89 VSS sharing phase. -/
structure RB89VSSCoalitionView (F : Type*) [Field F] (n : ℕ) (C : Finset (Fin n)) where
  /-- Shamir shares held by corrupt parties `i ∈ C`. -/
  shares : (i : C) → F
  /-- ICP masks held by corrupt parties `i ∈ C` for all verifiers. -/
  masks : (i : C) → Fin n → F
  /-- ICP check vectors held by corrupt verifiers `j ∈ C` for all parties `k`. -/
  checks : Fin n → (j : C) → Fˣ × F

/-- Active (malicious) adversary controlling coalition `C ⊆ Fin n` in RB89 VSS reconstruction:
chooses corrupt openings `(forgeShare, forgeMasks)` from `C`'s sharing-phase view, and adaptive
corrupt verification votes `forgeVotes` from `C`'s view together with all broadcast openings. -/
structure RB89VSSAdversary (F : Type*) [Field F] (n : ℕ) (C : Finset (Fin n)) where
  /-- Forged share broadcast by each corrupt party `i ∈ C`. -/
  forgeShare : RB89VSSCoalitionView F n C → (i : C) → F
  /-- Forged ICP masks broadcast by each corrupt party `i ∈ C`. -/
  forgeMasks : RB89VSSCoalitionView F n C → (i : C) → Fin n → F
  /-- Arbitrary verification votes cast by corrupt verifiers `j ∈ C`. -/
  forgeVotes :
    RB89VSSCoalitionView F n C → (Fin n → F) → (Fin n → Fin n → F) → (j : C) → Fin n → Bool

/-- Assemble an `RB89VSSState` from share vector `sh`, masks `y`, and multipliers `b`. -/
@[expose] def rb89VSSStateOf {F : Type*} [Field F] {n : ℕ} (sh : Fin n → F)
    (y : Fin n → Fin n → F) (b : Fin n → Fin n → Fˣ) : RB89VSSState F n where
  shares := sh
  masks := y
  checks i j := (b i j, sh i + (b i j : F) * y i j)

/-- Extract the sharing-phase view of coalition `C` from an `RB89VSSState`. -/
@[expose] def rb89VSSViewOf {F : Type*} [Field F] {n : ℕ} (C : Finset (Fin n))
    (st : RB89VSSState F n) : RB89VSSCoalitionView F n C where
  shares i := st.shares i.val
  masks i := st.masks i.val
  checks k j := st.checks k j.val

/-- Authenticate an arbitrary share vector `sh : Fin n → F` with fresh independent ICP check
vectors `(y, b) ← uniform ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ))`. -/
@[expose] noncomputable def rb89VSSAuth {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (sh : Fin n → F) : PMF (RB89VSSState F n) :=
  (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ))).map fun p =>
    rb89VSSStateOf sh p.1 p.2

/-- **RB89 Check-Vector VSS Sharing Phase**: samples uniform degree-`t` Shamir randomness
`r : Shamir.Randomness params` and authenticates the resulting shares `Shamir.share params r s`
with fresh independent ICP check vectors for every ordered `(intermediary, verifier)` pair. -/
@[expose] noncomputable def rb89VSSShare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (s : F) :
    PMF (RB89VSSState F n) :=
  (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
    rb89VSSAuth (Shamir.share params r s)

/-- Broadcast opened shares when honest parties `i ∉ C` send `st.shares i` and corrupt parties
`i ∈ C` send `adv.forgeShare (rb89VSSViewOf C st) ⟨i, hi⟩`. -/
@[expose] def rb89VSSOpenShares {F : Type*} [Field F] {n : ℕ} (C : Finset (Fin n))
    (adv : RB89VSSAdversary F n C) (st : RB89VSSState F n) (i : Fin n) : F :=
  if hi : i ∈ C then adv.forgeShare (rb89VSSViewOf C st) ⟨i, hi⟩ else st.shares i

/-- Broadcast opened ICP masks when honest parties `i ∉ C` send `st.masks i` and corrupt parties
`i ∈ C` send `adv.forgeMasks (rb89VSSViewOf C st) ⟨i, hi⟩`. -/
@[expose] def rb89VSSOpenMasks {F : Type*} [Field F] {n : ℕ} (C : Finset (Fin n))
    (adv : RB89VSSAdversary F n C) (st : RB89VSSState F n) (i : Fin n) : Fin n → F :=
  if hi : i ∈ C then adv.forgeMasks (rb89VSSViewOf C st) ⟨i, hi⟩ else st.masks i

/-- Verification votes `votes j i` (verifier `j` voting on party `i`'s opening): honest verifiers
`j ∉ C` run `icpVerify (st.checks i j) (openedShares i, openedMasks i j)`, while corrupt
verifiers `j ∈ C` output arbitrary adversarial votes. -/
@[expose] def rb89VSSVotes {F : Type*} [Field F] [DecidableEq F] {n : ℕ} (C : Finset (Fin n))
    (adv : RB89VSSAdversary F n C) (st : RB89VSSState F n) : Fin n → Fin n → Bool :=
  let oS := rb89VSSOpenShares C adv st
  let oM := rb89VSSOpenMasks C adv st
  fun j i =>
    if hj : j ∈ C then adv.forgeVotes (rb89VSSViewOf C st) oS oM ⟨j, hj⟩ i
    else icpVerify (st.checks i j) (oS i, oM i j)

/-- Party `i` is accepted in RB89 VSS iff at least `params.threshold + 1` verifiers vote `true`. -/
@[expose] def rb89Accepted {F : Type*} [Field F] {n : ℕ} (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) (i : Fin n) : Bool :=
  decide (params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i = true).card)

/-- Finset of parties accepted by at least `params.threshold + 1` verifiers. -/
@[expose] def rb89AcceptedSet {F : Type*} [Field F] {n : ℕ} (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => rb89Accepted params votes i = true

/-- **RB89 Check-Vector VSS Reconstruction**: Lagrange-interpolates the secret over the set
`rb89AcceptedSet params votes` of parties accepted by at least `t + 1` verifiers. -/
@[expose] noncomputable def rb89VSSReconstruct {F : Type*} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n))
    (votes : Fin n → Fin n → Bool) (openedShares : Fin n → F) : F :=
  Shamir.reconstruct params (rb89AcceptedSet params votes) (fun i => openedShares i.val)

/-- Synchronous 1-round broadcast opening step for RB89 VSS built on `broadcastSteps`:
every party `i` broadcasts `(openedShare i, openedMasks i) : F × (Fin n → F)`, and every verifier
`j` computes its local ICP verification vote vector across all `n` broadcast openings. -/
@[expose] def rb89VSSOpenBroadcastSteps {F : Type} [Field F] [DecidableEq F] (n : ℕ) :
    Steps (fun _ : Fin n => (F × (Fin n → F)) × (Fin n → Fˣ × F))
      (fun _ : Fin n => Fin n → Bool)
      (allToAllSchedule n (spec := noOracleSpec) (F × (Fin n → F))) :=
  broadcastSteps n (spec := noOracleSpec) (Msg := F × (Fin n → F))
    (fun _ st => st.1)
    (fun j st msgs i => icpVerify (st.2 i) ((msgs i).1, (msgs i).2 j))

/-- Evaluating `rb89VSSOpenBroadcastSteps` deterministically delivers all broadcast openings. -/
theorem evalWith_rb89VSSOpenBroadcastSteps {F : Type} [Field F] [DecidableEq F] (n : ℕ)
    (st : Fin n → (F × (Fin n → F)) × (Fin n → Fˣ × F)) :
    (rb89VSSOpenBroadcastSteps (F := F) n).evalWith noOracleWorld st =
      PMF.pure (fun j => receivedScheduleOfInbox j (fun i => (st i).1) (allPairs n)) := by
  rw [rb89VSSOpenBroadcastSteps]
  exact evalWith_broadcastSteps n
    (State := fun _ : Fin n => (F × (Fin n → F)) × (Fin n → Fˣ × F))
    (Out := fun _ : Fin n => Fin n → Bool)
    (fun _ s => s.1)
    (fun j s msgs i => icpVerify (s.2 i) ((msgs i).1, (msgs i).2 j)) noOracleWorld st

/-- On the delivered broadcast transcript, verifier `j` outputs its exact `icpVerify` vector. -/
theorem outputAt_rb89VSSOpenBroadcastSteps {F : Type} [Field F] [DecidableEq F] (n : ℕ)
    (j : Fin n) (st_j : (F × (Fin n → F)) × (Fin n → Fˣ × F))
    (msgs : Fin n → F × (Fin n → F)) :
    (rb89VSSOpenBroadcastSteps (F := F) n).outputAt j st_j
        (receivedScheduleOfInbox (spec := noOracleSpec) j msgs (allPairs n)) =
      fun i => icpVerify (st_j.2 i) ((msgs i).1, (msgs i).2 j) := by
  rw [rb89VSSOpenBroadcastSteps]
  exact outputAt_broadcastSteps n
    (State := fun _ : Fin n => (F × (Fin n → F)) × (Fin n → Fˣ × F))
    (Out := fun _ : Fin n => Fin n → Bool)
    (fun _ s => s.1)
    (fun j s msgs i => icpVerify (s.2 i) ((msgs i).1, (msgs i).2 j)) j st_j msgs

/-- **RB89 VSS Completeness (`t < n / 2`)**: under honest majority `2 * t + 1 ≤ n` and `|C| ≤ t`,
every honest party `i ∉ C` is accepted by all `n - |C| ≥ t + 1` honest verifiers, regardless of
corrupt parties' malicious votes. -/
theorem rb89VSS_honest_always_accepted {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89VSSAdversary F n C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n → Fin n → Fˣ)
    {i : Fin n} (hi : i ∉ C) :
    rb89Accepted params (rb89VSSVotes C adv (rb89VSSStateOf sh y b)) i = true := by
  simp only [rb89Accepted, decide_eq_true_eq]
  have hsub : Cᶜ ⊆ Finset.univ.filter
      (fun j => rb89VSSVotes C adv (rb89VSSStateOf sh y b) j i = true) := by
    intro j hj
    have hjC : j ∉ C := Finset.mem_compl.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp [rb89VSSVotes, rb89VSSOpenShares, rb89VSSOpenMasks, rb89VSSStateOf, hjC, hi]
  have hcard : params.threshold + 1 ≤ Cᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact hcard.trans (Finset.card_le_card hsub)

/-- Honest parties are always included in `rb89AcceptedSet`, so the accepted set is always
Shamir-authorized under `2 * t + 1 ≤ n` and `|C| ≤ t`. -/
private lemma rb89VSS_acceptedSet_authorized {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89VSSAdversary F n C)
    (sh : Fin n → F) (y : Fin n → Fin n → F) (b : Fin n → Fin n → Fˣ) :
    Shamir.authorized params
      (rb89AcceptedSet params (rb89VSSVotes C adv (rb89VSSStateOf sh y b))) := by
  have hsub : Cᶜ ⊆ rb89AcceptedSet params (rb89VSSVotes C adv (rb89VSSStateOf sh y b)) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      rb89VSS_honest_always_accepted params h2t C hC adv sh y b (Finset.mem_compl.mp hi)⟩
  have hcard : params.threshold + 1 ≤ Cᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact hcard.trans (Finset.card_le_card hsub)

/-- If reconstruction returns a value different from `s` on a genuine degree-`t` sharing, then
some corrupt party `i ∈ C` forged a tampered share `s'_i ≠ s_i` that fooled some honest verifier
`j ∉ C`. -/
private lemma exists_corrupt_forgery_of_reconstruct_ne {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89VSSAdversary F n C) (r : Shamir.Randomness params) (s : F)
    (y : Fin n → Fin n → F) (b : Fin n → Fin n → Fˣ)
    (hne : rb89VSSReconstruct params
        (rb89VSSVotes C adv (rb89VSSStateOf (Shamir.share params r s) y b))
        (rb89VSSOpenShares C adv (rb89VSSStateOf (Shamir.share params r s) y b)) ≠ s) :
    ∃ i ∈ C, ∃ j ∈ Cᶜ,
      let st := rb89VSSStateOf (Shamir.share params r s) y b
      rb89VSSOpenShares C adv st i ≠ Shamir.share params r s i ∧
        icpVerify (st.checks i j)
          (rb89VSSOpenShares C adv st i, rb89VSSOpenMasks C adv st i j) = true := by
  let st := rb89VSSStateOf (Shamir.share params r s) y b
  let votes := rb89VSSVotes C adv st
  have hauth := rb89VSS_acceptedSet_authorized params h2t C hC adv (Shamir.share params r s) y b
  obtain ⟨i, hiA, hiNe⟩ :
      ∃ i ∈ rb89AcceptedSet params votes,
        rb89VSSOpenShares C adv st i ≠ Shamir.share params r s i := by
    by_contra hall
    push Not at hall
    exact hne <| by
      rw [rb89VSSReconstruct, show (fun x : rb89AcceptedSet params votes =>
            rb89VSSOpenShares C adv st x.val) = fun x => Shamir.share params r s x.val from
          funext fun x => hall x.val x.property]
      exact Shamir.reconstruct_share_eq_secret params r s hauth
  have hiC : i ∈ C := by
    by_contra hiNotC
    exact hiNe (by simp [rb89VSSOpenShares, st, rb89VSSStateOf, hiNotC])
  obtain ⟨j, hjF, hjNotC⟩ : ∃ j ∈ Finset.univ.filter (fun j => votes j i = true), j ∉ C := by
    by_contra hallJ
    push Not at hallJ
    have hle := Finset.card_le_card fun j hj => hallJ j hj
    have hacc : params.threshold + 1 ≤ (Finset.univ.filter fun j => votes j i = true).card := by
      simpa [rb89Accepted] using (Finset.mem_filter.mp hiA).2
    omega
  exact ⟨i, hiC, j, Finset.mem_compl.mpr hjNotC, hiNe,
    by simpa [votes, rb89VSSVotes, hjNotC] using (Finset.mem_filter.mp hjF).2⟩

private def rb89VSSUpd {F : Type*} [Field F] {n : ℕ} (i₀ j₀ : Fin n)
    (ω : (Fin n → Fin n → F) × (Fin n → Fin n → Fˣ)) (u : Fˣ) :
    (Fin n → Fin n → F) × (Fin n → Fin n → Fˣ) :=
  (ω.1, Function.update ω.2 i₀ (Function.update (ω.2 i₀) j₀ u))

/-- Resampling `b i₀ j₀` leaves `rb89VSSViewOf C` unchanged when `j₀ ∉ C` and decomposes
`PMF.uniformOfFintype` along `u : Fˣ` at `(i₀, j₀)`. -/
private lemma rb89VSSAuth_upd_view_and_law {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) (sh : Fin n → F) {i₀ j₀ : Fin n} (hj₀ : j₀ ∉ C) :
    (∀ ω u, rb89VSSViewOf C (rb89VSSStateOf sh (rb89VSSUpd i₀ j₀ ω u).1
          (rb89VSSUpd i₀ j₀ ω u).2) =
        rb89VSSViewOf C (rb89VSSStateOf sh ω.1 ω.2)) ∧
      PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ)) =
        (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ))).bind fun ω =>
          (PMF.uniformOfFintype Fˣ).map fun u => rb89VSSUpd i₀ j₀ ω u := by
  let Ω := (Fin n → Fin n → F) × (Fin n → Fin n → Fˣ)
  let swap : Ω × Fˣ → Ω × Fˣ := fun q => (rb89VSSUpd i₀ j₀ q.1 q.2, q.1.2 i₀ j₀)
  have hswap : Function.Involutive swap := by
    rintro ⟨⟨y, b⟩, u⟩
    refine Prod.ext (Prod.ext rfl ?_) (by simp [swap, rb89VSSUpd])
    funext i j
    dsimp only [swap, rb89VSSUpd]
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = j₀
      · subst hj
        simp
      · simp
    · simp [hi]
  refine ⟨fun ⟨y, b⟩ u => ?_, (PMF.uniformOfFintype_bind_map_fst_equiv hswap.toPerm).symm⟩
  dsimp only [rb89VSSViewOf, rb89VSSStateOf, rb89VSSUpd]
  congr 1
  funext k ⟨j, hj⟩
  have hjne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
  by_cases hk : k = i₀
  · subst hk
    simp [hjne]
  · simp [hk]

/-- Resampling `b i₀ j₀` leaves the coalition view unchanged whenever verifier `j₀ ∉ C`, so each
corrupt-intermediary/honest-verifier pair `(i₀, j₀)` fails with probability at most `1 / (|F| - 1)`.
-/
private lemma rb89VSSAuth_pair_forgery_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) (adv : RB89VSSAdversary F n C)
    (sh : Fin n → F) {i₀ j₀ : Fin n} (hi₀ : i₀ ∈ C) (hj₀ : j₀ ∉ C) :
    ((PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ))).toOuterMeasure
      {p | let st := rb89VSSStateOf sh p.1 p.2
           rb89VSSOpenShares C adv st i₀ ≠ sh i₀ ∧
             icpVerify (st.checks i₀ j₀)
               (rb89VSSOpenShares C adv st i₀, rb89VSSOpenMasks C adv st i₀ j₀) = true}).toReal ≤
      (1 : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  obtain ⟨hview, hlaw⟩ := rb89VSSAuth_upd_view_and_law (F := F) C sh (i₀ := i₀) hj₀
  rw [hlaw]
  refine bind_map_uniformUnits_toReal_le_inv (PMF.uniformOfFintype _) (rb89VSSUpd i₀ j₀) _
    fun ω => ?_
  let s' := adv.forgeShare (rb89VSSViewOf C (rb89VSSStateOf sh ω.1 ω.2)) ⟨i₀, hi₀⟩
  let y' := adv.forgeMasks (rb89VSSViewOf C (rb89VSSStateOf sh ω.1 ω.2)) ⟨i₀, hi₀⟩ j₀
  by_cases hne : s' ≠ sh i₀
  · refine (linear_eq_subsingleton (sh i₀) s' (ω.1 i₀ j₀) y' hne).anti fun u hu => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, rb89VSSOpenShares, rb89VSSOpenMasks,
      hi₀, ↓reduceDIte, hview ω u] at hu
    simpa [icpVerify, rb89VSSStateOf, rb89VSSUpd, s', y'] using hu.2
  · intro u hu
    have h1 := hu.1
    simp only [rb89VSSOpenShares, hi₀, ↓reduceDIte, hview ω u] at h1
    exact (hne h1).elim

/-- Active reconstruction experiment on an authenticated sharing
`rb89VSSAuth (Shamir.share params r s)`. -/
@[expose] noncomputable def rb89VSSAuthRun {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : RB89VSSAdversary F n C)
    (r : Shamir.Randomness params) (s : F) : PMF F :=
  (rb89VSSAuth (Shamir.share params r s)).map fun st =>
    rb89VSSReconstruct params (rb89VSSVotes C adv st) (rb89VSSOpenShares C adv st)

/-- Full RB89 Check-Vector VSS sharing + active reconstruction experiment. -/
@[expose] noncomputable def rb89VSSRun {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : RB89VSSAdversary F n C) (s : F) : PMF F :=
  (rb89VSSShare params s).map fun st =>
    rb89VSSReconstruct params (rb89VSSVotes C adv st) (rb89VSSOpenShares C adv st)

/-- **Fixed-Randomness RB89 VSS Reconstruction Soundness (`t < n / 2`)**: for any fixed degree-`t`
Shamir randomness `r` and secret `s`, authenticating `Shamir.share params r s` with RB89 ICP check
vectors yields exact reconstruction of `s` except with probability at most
`t * (n - t) / (Fintype.card F - 1)` against any active coalition `|C| ≤ t` (`2 * t + 1 ≤ n`). -/
theorem rb89VSSAuth_reconstruct_sound_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89VSSAdversary F n C) (r : Shamir.Randomness params) (s : F) :
    ((rb89VSSAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  let μ := PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ))
  let badPair (ij : Fin n × Fin n) :
      Set ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ)) :=
    {p | let st := rb89VSSStateOf (Shamir.share params r s) p.1 p.2
         rb89VSSOpenShares C adv st ij.1 ≠ Shamir.share params r s ij.1 ∧
           icpVerify (st.checks ij.1 ij.2)
             (rb89VSSOpenShares C adv st ij.1, rb89VSSOpenMasks C adv st ij.1 ij.2) = true}
  have hsub :
      (fun p : (Fin n → Fin n → F) × (Fin n → Fin n → Fˣ) =>
          let st := rb89VSSStateOf (Shamir.share params r s) p.1 p.2
          rb89VSSReconstruct params (rb89VSSVotes C adv st) (rb89VSSOpenShares C adv st)) ⁻¹'
        {s' | s' ≠ s} ⊆ ⋃ ij ∈ C ×ˢ Cᶜ, badPair ij := by
    intro p hp
    obtain ⟨i, hiC, j, hjCc, h1, h2⟩ :=
      exists_corrupt_forgery_of_reconstruct_ne params h2t C hC adv r s p.1 p.2 hp
    exact Set.mem_biUnion (x := (i, j)) (Finset.mem_product.mpr ⟨hiC, hjCc⟩) ⟨h1, h2⟩
  have hcard_le : (C ×ˢ Cᶜ).card ≤ params.threshold * (n - params.threshold) := by
    rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
    exact mul_sub_le_threshold hC h2t
  rw [rb89VSSAuthRun, rb89VSSAuth, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  calc (μ.toOuterMeasure _).toReal
      ≤ (μ.toOuterMeasure (⋃ ij ∈ C ×ˢ Cᶜ, badPair ij)).toReal :=
        PMF.toOuterMeasure_toReal_mono μ hsub
    _ ≤ ∑ ij ∈ C ×ˢ Cᶜ, (μ.toOuterMeasure (badPair ij)).toReal :=
        PMF.toOuterMeasure_toReal_biUnion_finset_le μ (C ×ˢ Cᶜ) badPair
    _ ≤ ∑ _ij ∈ C ×ˢ Cᶜ, (1 : ℝ) / ((Fintype.card F : ℝ) - 1) :=
        Finset.sum_le_sum fun ij hij => rb89VSSAuth_pair_forgery_le C adv
          (Shamir.share params r s) (Finset.mem_product.mp hij).1
          (Finset.mem_compl.mp (Finset.mem_product.mp hij).2)
    _ = ((C ×ˢ Cᶜ).card : ℝ) / ((Fintype.card F : ℝ) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le)
          (le_of_lt (card_field_sub_one_pos (F := F)))

/-- **RB89 Check-Vector VSS Reconstruction Soundness (`t < n / 2`)**: under honest majority
`2 * t + 1 ≤ n`, against any active coalition `C` of size `≤ t`, `rb89VSSReconstruct` recovers the
exact secret `s` except with probability at most `t * (n - t) / (Fintype.card F - 1)`. -/
theorem rb89VSS_reconstruct_sound_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89VSSAdversary F n C) (s : F) :
    ((rb89VSSRun params C adv s).toOuterMeasure {s' | s' ≠ s}).toReal ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  have hrun :
      rb89VSSRun params C adv s =
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
          rb89VSSAuthRun params C adv r s := by
    rw [rb89VSSRun, rb89VSSShare, PMF.map_bind]
    rfl
  rw [hrun]
  have hpos :
      (0 : ℝ) ≤ ((params.threshold * (n - params.threshold) : ℕ) : ℝ) /
        ((Fintype.card F : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt (card_field_sub_one_pos (F := F)))
  have hbound :
      ((PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
        rb89VSSAuthRun params C adv r s).toOuterMeasure {s' | s' ≠ s} ≤
        ENNReal.ofReal
          (((params.threshold * (n - params.threshold) : ℕ) : ℝ) /
            ((Fintype.card F : ℝ) - 1)) := by
    refine PMF.toOuterMeasure_bind_le _ _ _ fun r => ?_
    ennreal_to_real
    exact rb89VSSAuth_reconstruct_sound_le params h2t C hC adv r s
  ennreal_to_real using hbound

/-- Bijection masking all honest-share check vectors held by corrupt verifiers `j ∈ C`. -/
private def rb89MaskEquiv {F : Type*} [Field F] {n : ℕ} (C : Finset (Fin n)) (sh : Fin n → F) :
    ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ)) ≃
      ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ)) where
  toFun p :=
    (fun k j => if k ∉ C ∧ j ∈ C then sh k + (p.2 k j : F) * p.1 k j else p.1 k j, p.2)
  invFun q :=
    (fun k j =>
      if k ∉ C ∧ j ∈ C then (((q.2 k j)⁻¹ : Fˣ) : F) * (q.1 k j - sh k) else q.1 k j, q.2)
  left_inv p := by
    rcases p with ⟨y, b⟩
    refine Prod.ext (funext fun k => funext fun j => ?_) rfl
    by_cases h : k ∉ C ∧ j ∈ C
    · simp [h]
    · simp [h]
  right_inv q := by
    rcases q with ⟨z, b⟩
    refine Prod.ext (funext fun k => funext fun j => ?_) rfl
    by_cases h : k ∉ C ∧ j ∈ C
    · simp [h]
    · simp [h]

/-- Reconstructs a coalition view from uniform shares `shC : C → F` and masked randomness `(z, b)`
without accessing any honest party's share. -/
@[expose] def rb89SimViewOf {F : Type*} [Field F] {n : ℕ} (C : Finset (Fin n)) (shC : C → F)
    (z : Fin n → Fin n → F) (b : Fin n → Fin n → Fˣ) : RB89VSSCoalitionView F n C where
  shares := shC
  masks i := z i.val
  checks k j :=
    if hk : k ∈ C then (b k j.val, shC ⟨k, hk⟩ + (b k j.val : F) * z k j.val)
    else (b k j.val, z k j.val)

/-- Secret-independent coalition view simulator for `rb89VSSShare`. -/
@[expose] noncomputable def rb89VSSViewSim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Finset (Fin n)) : PMF (RB89VSSCoalitionView F n C) :=
  (PMF.uniformOfFintype (C → F)).bind fun shC =>
    (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ))).map fun p =>
      rb89SimViewOf C shC p.1 p.2

/-- For every secret `s` and coalition `C` of size `≤ t`, the exact marginal distribution of `C`'s
sharing-phase view equals the secret-independent simulator `rb89VSSViewSim C`. -/
theorem rb89VSS_view_eq_sim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold) (s : F) :
    (rb89VSSShare params s).map (rb89VSSViewOf C) = rb89VSSViewSim C := by
  have hinner : ∀ r : Shamir.Randomness params,
      (rb89VSSAuth (Shamir.share params r s)).map (rb89VSSViewOf C) =
        (PMF.uniformOfFintype ((Fin n → Fin n → F) × (Fin n → Fin n → Fˣ))).map fun p =>
          rb89SimViewOf C (fun i : C => Shamir.share params r s i.val) p.1 p.2 := by
    intro r
    rw [rb89VSSAuth, PMF.map_comp]
    relabel_uniform (rb89MaskEquiv C (Shamir.share params r s))
    dsimp only [Function.comp_def, rb89VSSViewOf, rb89VSSStateOf, rb89SimViewOf, rb89MaskEquiv,
      Equiv.coe_fn_mk]
    congr 1
    · funext ⟨i, hi⟩ j
      simp [hi]
    · funext k ⟨j, hj⟩
      by_cases hk : k ∈ C
      · simp [hk]
      · simp [hk, hj]
  rw [rb89VSSShare, PMF.map_bind]
  simp_rw [hinner]
  rw [rb89VSSViewSim, ← Shamir.uniformOfFintype_map_restrict_share params C hC s, PMF.bind_map]
  rfl

/-- **RB89 Check-Vector VSS Perfect Privacy**: for any coalition `C` with `C.card ≤ t`, the full
sharing-phase view of `C` (Shamir shares, ICP masks, and all check vectors held by `C`) has the
exact same distribution for any two secrets `s₁, s₂ : F`. -/
theorem rb89VSS_privacy {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold) (s₁ s₂ : F) :
    (rb89VSSShare params s₁).map (rb89VSSViewOf C) =
      (rb89VSSShare params s₂).map (rb89VSSViewOf C) := by
  rw [rb89VSS_view_eq_sim params C hC s₁, rb89VSS_view_eq_sim params C hC s₂]

end RB89VSS

/-! ### 4. Active Honest-Majority (`t < n / 2`) Multiplication Gate -/

section RB89Multiplication

/-- Active adversary against the RB89 honest-majority multiplication gate for coalition `C`:
chooses corrupt product-share values `corruptProdShare` for `j ∈ C`, an arbitrary blinding product
`corruptBlindProd`, and sequentially adaptive RB89 VSS reconstruction adversaries for opening `z`,
the verification check `Δ`, and the degree-reduced output shares. -/
structure RB89MulAdversary (F : Type*) [Field F] (n : ℕ) (C : Finset (Fin n)) where
  /-- Corrupt parties' submitted local product values `d'_j` (`j ∈ C`). -/
  corruptProdShare : (j : C) → F
  /-- Possibly corrupted blinding product `w'` (honestly `m * b`). -/
  corruptBlindProd : F
  /-- Adaptive VSS reconstruction adversary for opening `z = m + e * a`. -/
  advZ : Fˣ → RB89VSSAdversary F n C
  /-- Adaptive VSS reconstruction adversary for opening `Δ = w' + e * D' - z * b`. -/
  advDelta : Fˣ → F → RB89VSSAdversary F n C
  /-- Adaptive VSS reconstruction adversary for reconstructing the degree-reduced product. -/
  advOut : Fˣ → F → F → RB89VSSAdversary F n C

/-- Submitted local product vector: honest parties `j ∉ C` use `share r₁ a j * share r₂ b j`,
while corrupt parties `j ∈ C` submit `adv.corruptProdShare ⟨j, hj⟩`. -/
@[expose] noncomputable def rb89MulSubmitted {F : Type*} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : RB89MulAdversary F n C)
    (r₁ r₂ : Shamir.Randomness params) (a b : F) (j : Fin n) : F :=
  if hj : j ∈ C then adv.corruptProdShare ⟨j, hj⟩
  else Shamir.share params r₁ a j * Shamir.share params r₂ b j

/-- Degree-reduced product shares obtained by applying `BGW.bgwDegreeReduceShare` to the parties'
degree-`t` re-sharings of `rb89MulSubmitted`. -/
@[expose] noncomputable def rb89MulProdShares {F : Type*} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : RB89MulAdversary F n C)
    (r₁ r₂ : Shamir.Randomness params) (a b : F)
    (r_sub : Fin n → Shamir.Randomness params) (i : Fin n) : F :=
  bgwDegreeReduceShare params
    (fun j k => Shamir.share params (r_sub j) (rb89MulSubmitted params C adv r₁ r₂ a b j) k) i

/-- `rb89MulProdShares` is a genuine degree-`t` Shamir sharing of the Lagrange-recombined secret
`Shamir.Polynomial.reconstruct params.point (rb89MulSubmitted ...)` under `bgwReducedRandomness`. -/
theorem rb89MulProdShares_eq_share {F : Type*} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : RB89MulAdversary F n C)
    (r₁ r₂ : Shamir.Randomness params) (a b : F)
    (r_sub : Fin n → Shamir.Randomness params) (i : Fin n) :
    rb89MulProdShares params C adv r₁ r₂ a b r_sub i =
      Shamir.share params (bgwReducedRandomness params r_sub)
        (Shamir.Polynomial.reconstruct params.point
          (rb89MulSubmitted params C adv r₁ r₂ a b)) i :=
  bgwDegreeReduceShare_share params r_sub (rb89MulSubmitted params C adv r₁ r₂ a b) i

/-- When every party submits its true local product `share r₁ a j * share r₂ b j`, reconstructing
`rb89MulProdShares` over any authorized set recovers `a * b` under `2 * t + 1 ≤ n`. -/
theorem rb89MulProdShares_honest_reconstruct {F : Type*} [Field F] {n : ℕ}
    (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (adv : RB89MulAdversary F n C)
    (r₁ r₂ : Shamir.Randomness params) (a b : F)
    (r_sub : Fin n → Shamir.Randomness params)
    (hhon : ∀ j : C, adv.corruptProdShare j =
      Shamir.share params r₁ a j.val * Shamir.share params r₂ b j.val)
    {S : Finset (Fin n)} (hS : Shamir.authorized params S) :
    Shamir.reconstruct params S
        (fun i : S => rb89MulProdShares params C adv r₁ r₂ a b r_sub i) = a * b := by
  have hsub : rb89MulSubmitted params C adv r₁ r₂ a b =
      fun j => Shamir.share params r₁ a j * Shamir.share params r₂ b j := by
    ext j
    by_cases hj : j ∈ C
    · simp [rb89MulSubmitted, hj, hhon ⟨j, hj⟩]
    · simp [rb89MulSubmitted, hj]
  have hprod :
      (fun i : S => rb89MulProdShares params C adv r₁ r₂ a b r_sub i) =
        fun i : S => bgwDegreeReduceShare params
          (fun j k => Shamir.share params (r_sub j)
            (Shamir.share params r₁ a j * Shamir.share params r₂ b j) k) i := by
    ext i
    simp [rb89MulProdShares, hsub]
  rw [hprod]
  exact reconstruct_bgwDegreeReduceShare_mul_eq_mul params
    (by simpa [Fintype.card_fin] using (by omega : 2 * params.threshold < n))
    r₁ r₂ a b r_sub hS

/-- **RB89 Honest-Majority Active Multiplication Gate (`t < n / 2`)**:
combines `BGW.bgwDegreeReduceShare` (producing degree-`t` shares `rb89MulProdShares` of the
recombined product `D'`) with a random challenge `e ← uniform Fˣ` and three RB89 Check-Vector VSS
reconstructions opening `z = m + e * a`, `Δ = w' + e * D' - z * b`, and the output `D'`.
Returns `(accepted, reconstructedOutput)` where `accepted := decide (Δ_rec = 0)`. -/
@[expose] noncomputable def rb89HonestMajorityMul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (C : Finset (Fin n)) (adv : RB89MulAdversary F n C)
    (r₁ r₂ r_m r_w : Shamir.Randomness params) (r_sub : Fin n → Shamir.Randomness params)
    (a b m : F) : PMF (Bool × F) :=
  let D' := Shamir.Polynomial.reconstruct params.point (rb89MulSubmitted params C adv r₁ r₂ a b)
  let R_prod := bgwReducedRandomness params r_sub
  (PMF.uniformOfFintype Fˣ).bind fun e =>
    (rb89VSSAuthRun params C (adv.advZ e) (r_m + (e : F) • r₁) (m + (e : F) * a)).bind fun z =>
      (rb89VSSAuthRun params C (adv.advDelta e z)
          (r_w + (e : F) • R_prod - z • r₂)
          (adv.corruptBlindProd + (e : F) * D' - z * b)).bind fun delta =>
        ((rb89VSSAuth (rb89MulProdShares params C adv r₁ r₂ a b r_sub)).map fun st =>
          rb89VSSReconstruct params (rb89VSSVotes C (adv.advOut e z delta) st)
            (rb89VSSOpenShares C (adv.advOut e z delta) st)).map fun out =>
          (decide (delta = 0), out)

/-- Honest execution of an RB89 VSS adversary (zero corruption, `C = ∅`). -/
@[expose] def rb89VSSHonestAdv {F : Type*} [Field F] (n : ℕ) : RB89VSSAdversary F n ∅ where
  forgeShare _ i := (Finset.notMem_empty i.val i.property).elim
  forgeMasks _ i := (Finset.notMem_empty i.val i.property).elim
  forgeVotes _ _ _ j := (Finset.notMem_empty j.val j.property).elim

/-- Honest execution of `rb89HonestMajorityMul` (`C = ∅`, `w' = m * b`). -/
@[expose] def rb89MulHonestAdv {F : Type*} [Field F] (n : ℕ) (m b : F) :
    RB89MulAdversary F n ∅ where
  corruptProdShare j := (Finset.notMem_empty j.val j.property).elim
  corruptBlindProd := m * b
  advZ _ := rb89VSSHonestAdv n
  advDelta _ _ := rb89VSSHonestAdv n
  advOut _ _ _ := rb89VSSHonestAdv n

private lemma rb89VSSAuthRun_empty_eq_pure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n))
    (h2t : 2 * params.threshold + 1 ≤ n) (r : Shamir.Randomness params) (s : F) :
    rb89VSSAuthRun params ∅ (rb89VSSHonestAdv n) r s = PMF.pure s := by
  rw [rb89VSSAuthRun, rb89VSSAuth, PMF.map_comp]
  have hconst :
      ((fun st => rb89VSSReconstruct params (rb89VSSVotes ∅ (rb89VSSHonestAdv n) st)
          (rb89VSSOpenShares ∅ (rb89VSSHonestAdv n) st)) ∘
        fun p : (Fin n → Fin n → F) × (Fin n → Fin n → Fˣ) =>
          rb89VSSStateOf (Shamir.share params r s) p.1 p.2) =
        Function.const _ s := by
    funext ⟨y, b⟩
    dsimp only [Function.comp_def, Function.const_apply]
    have hauth := rb89VSS_acceptedSet_authorized params h2t ∅ (by simp)
      (rb89VSSHonestAdv n) (Shamir.share params r s) y b
    have hopen :
        (fun i : rb89AcceptedSet params
            (rb89VSSVotes ∅ (rb89VSSHonestAdv n)
              (rb89VSSStateOf (Shamir.share params r s) y b)) =>
          rb89VSSOpenShares ∅ (rb89VSSHonestAdv n)
            (rb89VSSStateOf (Shamir.share params r s) y b) i.val) =
        fun i => Shamir.share params r s i.val := by
      ext i
      simp [rb89VSSOpenShares, rb89VSSStateOf]
    rw [rb89VSSReconstruct, hopen]
    exact Shamir.reconstruct_share_eq_secret params r s hauth
  rw [hconst, PMF.map_const]

/-- **Completeness of RB89 Honest-Majority Multiplication**: when all parties follow the protocol
(`C = ∅`, `w' = m * b`, `2 * t + 1 ≤ n`), every supported execution accepts and outputs `a * b`. -/
theorem rb89_honestMajority_mul_complete {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (r₁ r₂ r_m r_w : Shamir.Randomness params) (r_sub : Fin n → Shamir.Randomness params)
    (a b m : F) {res : Bool × F}
    (hres : res ∈ (rb89HonestMajorityMul params ∅ (rb89MulHonestAdv n m b)
      r₁ r₂ r_m r_w r_sub a b m).support) :
    res = (true, a * b) := by
  have hsub : rb89MulSubmitted params ∅ (rb89MulHonestAdv n m b) r₁ r₂ a b =
      fun j => Shamir.share params r₁ a j * Shamir.share params r₂ b j := by
    ext j
    simp [rb89MulSubmitted]
  have hD :
      Shamir.Polynomial.reconstruct params.point
        (rb89MulSubmitted params ∅ (rb89MulHonestAdv n m b) r₁ r₂ a b) = a * b := by
    rw [hsub]
    exact Shamir.reconstruct_mul_share_eq_mul params
      (by simpa [Fintype.card_fin] using (by omega : 2 * params.threshold < n)) r₁ r₂ a b
  have hprod :
      rb89MulProdShares params ∅ (rb89MulHonestAdv n m b) r₁ r₂ a b r_sub =
        Shamir.share params (bgwReducedRandomness params r_sub) (a * b) := by
    ext i
    rw [rb89MulProdShares_eq_share, hD]
  have heq :
      rb89HonestMajorityMul params ∅ (rb89MulHonestAdv n m b) r₁ r₂ r_m r_w r_sub a b m =
        PMF.pure (true, a * b) := by
    dsimp only [rb89HonestMajorityMul]
    rw [hD, hprod]
    have hinner : ∀ e : Fˣ,
        (rb89VSSAuthRun params ∅ (rb89VSSHonestAdv n) (r_m + (e : F) • r₁)
            (m + (e : F) * a)).bind (fun z =>
          (rb89VSSAuthRun params ∅ (rb89VSSHonestAdv n)
              (r_w + (e : F) • bgwReducedRandomness params r_sub - z • r₂)
              (m * b + (e : F) * (a * b) - z * b)).bind fun delta =>
            ((rb89VSSAuth (Shamir.share params (bgwReducedRandomness params r_sub) (a * b))).map
              fun st =>
                rb89VSSReconstruct params (rb89VSSVotes ∅ (rb89VSSHonestAdv n) st)
                  (rb89VSSOpenShares ∅ (rb89VSSHonestAdv n) st)).map fun out =>
              (decide (delta = 0), out)) = PMF.pure (true, a * b) := by
      intro e
      rw [rb89VSSAuthRun_empty_eq_pure params h2t, PMF.pure_bind]
      have hzero : m * b + (e : F) * (a * b) - (m + (e : F) * a) * b = 0 := by ring
      rw [hzero, rb89VSSAuthRun_empty_eq_pure params h2t, PMF.pure_bind]
      change (rb89VSSAuthRun params ∅ (rb89VSSHonestAdv n)
          (bgwReducedRandomness params r_sub) (a * b)).map
            (fun out => (decide ((0 : F) = 0), out))
        = PMF.pure (true, a * b)
      rw [rb89VSSAuthRun_empty_eq_pure params h2t, PMF.pure_map]
      simp
    simp only [rb89MulHonestAdv]
    simp_rw [hinner]
    exact PMF.bind_const _ _
  rw [heq, PMF.mem_support_pure_iff] at hres
  exact hres

/-- Probability that the nonzero challenge `e ← Fˣ` hits the unique root forcing `Δ = 0` when
`D' ≠ a * b` is at most `1 / (|F| - 1)`. -/
private lemma rb89Mul_challenge_bad_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (w' D' a b m : F) :
    ((PMF.uniformOfFintype Fˣ).toOuterMeasure
      ({e : Fˣ | D' = a * b ∨ (w' - m * b) + (e : F) * (D' - a * b) ≠ 0}ᶜ)).toReal ≤
      (1 : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  refine toOuterMeasure_uniformUnits_le_inv _ ?_
  by_cases hD : D' = a * b
  · intro e he
    exfalso
    exact he (Or.inl hD)
  · refine (affine_root_subsingleton (w' - m * b) (D' - a * b) (sub_ne_zero.mpr hD)).anti ?_
    intro e he
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at he
    exact he.2

/-- Conditional failure probability of the final `advOut` VSS opening once `e` avoids the bad root
and `z`, `delta` reconstruct honestly. -/
private lemma rb89Mul_openOut_fail_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89MulAdversary F n C)
    (R_prod : Shamir.Randomness params) (D' a b m : F) (e : Fˣ) (z delta : F)
    (he1 : D' = a * b ∨ (adv.corruptBlindProd - m * b) + (e : F) * (D' - a * b) ≠ 0)
    (hz : z = m + (e : F) * a)
    (hdelta : delta = adv.corruptBlindProd + (e : F) * D' - z * b) :
    (((rb89VSSAuthRun params C (adv.advOut e z delta) R_prod D').map
        fun out => (decide (delta = 0), out)).toOuterMeasure
        {res : Bool × F | res.1 = true ∧ res.2 ≠ a * b}).toReal ≤
      ((params.threshold * (n - params.threshold) : ℕ) : ℝ) /
        ((Fintype.card F : ℝ) - 1) := by
  let fail : Set (Bool × F) := {res | res.1 = true ∧ res.2 ≠ a * b}
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hacc : delta = 0
  · have hDeq : D' = a * b := he1.resolve_right fun hne => hne <| by
      have h0 : adv.corruptBlindProd + (e : F) * D' - (m + (e : F) * a) * b = 0 := by
        rw [← hz]
        exact hdelta.symm.trans hacc
      linear_combination h0
    exact (PMF.toOuterMeasure_toReal_mono _ fun out hout => by
        simpa [fail, hDeq] using hout.2).trans
      (rb89VSSAuth_reconstruct_sound_le params h2t C hC (adv.advOut e z delta) R_prod D')
  · rw [show (fun out => (decide (delta = 0), out)) ⁻¹' fail = ∅ by ext; simp [fail, hacc]]
    simpa using div_nonneg (Nat.cast_nonneg (params.threshold * (n - params.threshold)))
      (le_of_lt (card_field_sub_one_pos (F := F)))

/-- **Soundness of RB89 Honest-Majority Active Multiplication (`t < n / 2`)**:
combining `BGW.bgwDegreeReduceShare` with RB89 Check-Vector VSS and a single nonzero challenge
`e ← uniform Fˣ`, against any active coalition `C` of size `≤ t` (`2 * t + 1 ≤ n`), the
probability that the multiplication gate accepts (`res.1 = true`) yet outputs a wrong product
(`res.2 ≠ a * b`) is at most `(3 * t * (n - t) + 1) / (Fintype.card F - 1)`. -/
theorem rb89_honestMajority_mul_sound_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89MulAdversary F n C)
    (r₁ r₂ r_m r_w : Shamir.Randomness params) (r_sub : Fin n → Shamir.Randomness params)
    (a b m : F) :
    ((rb89HonestMajorityMul params C adv r₁ r₂ r_m r_w r_sub a b m).toOuterMeasure
      {res | res.1 = true ∧ res.2 ≠ a * b}).toReal ≤
      ((3 * (params.threshold * (n - params.threshold)) + 1 : ℕ) : ℝ) /
        ((Fintype.card F : ℝ) - 1) := by
  let D' := Shamir.Polynomial.reconstruct params.point (rb89MulSubmitted params C adv r₁ r₂ a b)
  let R_prod := bgwReducedRandomness params r_sub
  let fail : Set (Bool × F) := {res | res.1 = true ∧ res.2 ≠ a * b}
  let εV : ℝ :=
    ((params.threshold * (n - params.threshold) : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1)
  have hεV : 0 ≤ εV :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt (card_field_sub_one_pos (F := F)))
  have hprod :
      rb89MulProdShares params C adv r₁ r₂ a b r_sub = Shamir.share params R_prod D' :=
    funext (rb89MulProdShares_eq_share params C adv r₁ r₂ a b r_sub)
  let pre1 : Set Fˣ :=
    {e | D' = a * b ∨ (adv.corruptBlindProd - m * b) + (e : F) * (D' - a * b) ≠ 0}
  have hstep1 := rb89Mul_challenge_bad_le adv.corruptBlindProd D' a b m
  have hmain :
      ((rb89HonestMajorityMul params C adv r₁ r₂ r_m r_w r_sub a b m).toOuterMeasure fail).toReal ≤
        ((PMF.uniformOfFintype Fˣ).toOuterMeasure pre1ᶜ).toReal + (εV + (εV + εV)) := by
    unfold rb89HonestMajorityMul
    dsimp only
    refine PMF.toOuterMeasure_bind_failure_toReal_le _ _ pre1 fail (by linarith) fun e _ he1 => ?_
    have hZ := rb89VSSAuth_reconstruct_sound_le params h2t C hC (adv.advZ e)
      (r_m + (e : F) • r₁) (m + (e : F) * a)
    refine (PMF.toOuterMeasure_bind_failure_toReal_le _ _ {z | z = m + (e : F) * a} fail
      (error := εV + εV) (by linarith) fun z _ hz => ?_).trans (add_le_add hZ le_rfl)
    let Δ_true := adv.corruptBlindProd + (e : F) * D' - z * b
    have hDelta := rb89VSSAuth_reconstruct_sound_le params h2t C hC (adv.advDelta e z)
      (r_w + (e : F) • R_prod - z • r₂) Δ_true
    refine (PMF.toOuterMeasure_bind_failure_toReal_le _ _ {d | d = Δ_true} fail
      (error := εV) hεV fun delta _ hdelta => ?_).trans (add_le_add hDelta le_rfl)
    rw [hprod]
    exact rb89Mul_openOut_fail_le params h2t C hC adv R_prod D' a b m e z delta he1 hz hdelta
  calc ((rb89HonestMajorityMul params C adv r₁ r₂ r_m r_w r_sub a b m).toOuterMeasure fail).toReal
      ≤ (1 : ℝ) / ((Fintype.card F : ℝ) - 1) + (εV + (εV + εV)) :=
        hmain.trans (add_le_add hstep1 le_rfl)
    _ = ((3 * (params.threshold * (n - params.threshold)) + 1 : ℕ) : ℝ) /
          ((Fintype.card F : ℝ) - 1) := by
        simp only [εV, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring

/-- Clean `O(n² / (|F| - 1))` soundness bound for active `t < n / 2` RB89 multiplication:
since `3 * t * (n - t) + 1 ≤ n²` whenever `2 * t + 1 ≤ n`, the active failure probability is
bounded by `n² / (Fintype.card F - 1)`. -/
theorem rb89_honestMajority_mul_sound_le_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (params : Shamir.Params F (Fin n)) (h2t : 2 * params.threshold + 1 ≤ n)
    (C : Finset (Fin n)) (hC : C.card ≤ params.threshold)
    (adv : RB89MulAdversary F n C)
    (r₁ r₂ r_m r_w : Shamir.Randomness params) (r_sub : Fin n → Shamir.Randomness params)
    (a b m : F) :
    ((rb89HonestMajorityMul params C adv r₁ r₂ r_m r_w r_sub a b m).toOuterMeasure
      {res | res.1 = true ∧ res.2 ≠ a * b}).toReal ≤
      ((n ^ 2 : ℕ) : ℝ) / ((Fintype.card F : ℝ) - 1) := by
  refine (rb89_honestMajority_mul_sound_le params h2t C hC adv r₁ r₂ r_m r_w r_sub a b m).trans ?_
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (card_field_sub_one_pos (F := F)))
  exact_mod_cast three_mul_threshold_add_one_le_sq h2t

end RB89Multiplication

end Cslib.Crypto.Protocols.MPC
