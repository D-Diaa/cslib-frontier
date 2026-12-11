/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Security
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.SimplePIR

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.CenteredBinomial
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Zero-Hint HintlessPIR Instantiation of `OfflineOnlineCPIR`

Instantiates the unified `OfflineOnlineCPIR` interface with scaled-parameter zero-hint HintlessPIR
(motivated by [LiMicciancioRaykovaSchultzWu2024], tracked under `#12909`), wrapping the
deterministic algebraic protocol, fixed-width codecs, and security infrastructure in
`HintlessPIR.Basic` and `HintlessPIR.Security` on a single shared sampler:

* **CRS**: uniform public matrix `A : Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))` (`sampleCRS :=
  LWE.sampleMatrix c (n κ) (w κ)`), database-independent.
* **Client setup upload**: empty (`HasSetupUploadBound 0`).
* **Server preprocessing / DB hint**: deterministic `serverPreprocess` caches
  `H = simplePIRHint D A` inside `ServerState` and sends `hintWire = []` (**`HasHintBound 0`**, so
  `clientInit_db_indep_of_hintBound_zero` proves `clientInit` is completely independent of `D`).
* **Online upload / download**: exact unframed fixed-width wire bounds `hintlessUploadBits` and
  `hintlessDownloadBits` per query via `serializeHintlessQueryFixed` /
  `serializeHintlessAnswerFixed` and total deserializers (`deserializeHintlessQueryFixed`,
  `deserializeHintlessAnswerFixed`).
* **Asymptotic adaptive privacy**: `isMultiQueryCompPrivate_hintlessPIROfflineOnline` establishes
  full uniform strict-PPT multi-query adaptive privacy `IsMultiQueryCompPrivate` under standard
  `DecisionLWE`, rank-1 `DecisionModuleLWE`, `ProbComp.sampleModNat` RLWE approximation, and zero
  circular-security assumptions.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.hintlessParams`: per-`κ` `HintlessPIRParams` record for
  fixed `(r, c, B)` and parameter schedules `(n, w, m, Q)`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline`: scaled-parameter zero-hint
  HintlessPIR `OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B))` protocol with centered LWE secret
  lift `s_int k = (s k).valMinAbs`.
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessRLWEPolyNoise`,
  `hintlessRLWEErrorLaw`, `hintlessQueryWordLaw`, `hintlessSimQueryWord`,
  `hintlessStepMLWEDist`, `hintlessStepLWEDist`: concrete and asymptotic two-hybrid reduction terms.
* `Cslib.Crypto.Protocols.PIR.Computational.extractCenteredRLWECtVecFixed`,
  `computeCenteredRLWECtVecFixed`, `computeHintlessQueryWord`, `sampleApproxRLWECtVecFixed`,
  `hintlessQueryWordSamp`, `hintlessSimQueryWordSamp`, `hintlessStepMLWEWordDistinguisher`,
  `hintlessStepLWEWordDistinguisher`: uniform strict-PPT word-level hybrid reductions.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.hasSetupUploadBound_hintlessPIROfflineOnline`,
  `hasHintBound_hintlessPIROfflineOnline`, `hasUploadBound_hintlessPIROfflineOnline`,
  `hasDownloadBound_hintlessPIROfflineOnline`: exact unframed concrete wire bounds (`0` setup
  upload, `0` offline hint, `hintlessUploadBits` upload, `hintlessDownloadBits` download).
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_hintlessPIROfflineOnline`: unbounded-query
  zero-error correctness (`IsCorrect`, hence `IsCorrectFor Q` for every `Q`).
* `Cslib.Crypto.Protocols.PIR.Computational.hintlessPIROfflineOnline_ideal_advantage_le`,
  `hintlessPIROfflineOnline_multiQueryAdvantage_le`: concrete adaptive `Q`-query bounds on the
  shared CRS `A` with zero circular-security assumption.
* `Cslib.Crypto.Protocols.PIR.Computational.isMultiQueryCompPrivate_hintlessPIROfflineOnline`:
  asymptotic uniform strict-PPT `Q`-query adaptive privacy `IsMultiQueryCompPrivate` from
  `DecisionLWE` and rank-1 `DecisionModuleLWE`.

## Scope and modeling boundaries

* **Security model**: Models an honest-but-curious server observing `ServerView`
  `(A, [], [], (q_0, ..., q_{Q-1}))` on a single shared public matrix `A`, with zero
  circular-security assumption (covering direct-RLWE `hintlessQuery` without InspiRING
  key-switching keys).
* **Fixed parameters and deterministic strategies**: Database dimensions `(r, c, B)`, database `D`,
  and query count `Q` are fixed outside `κ`, and adaptive query selection uses deterministic
  `AdaptiveQueryStrategy` maps observing `(crs, setupUploadWire, hintWire, priorQueryWires)`
  without shared random coins with the server distinguisher.
* **Shared distribution**: Correctness (`isCorrect_hintlessPIROfflineOnline`) and adaptive
  multi-query privacy (`hintlessPIROfflineOnline_multiQueryAdvantage_le`,
  `isMultiQueryCompPrivate_hintlessPIROfflineOnline`) are proved on the exact same
  `hintlessPIROfflineOnline` execution trace.
* **Original formalization**: Fixed-width codecs, `OfflineOnlineCPIR` packaging, adaptive
  `Q`-query two-hybrid reduction, and uniform strict-PPT `sampleModNat` lifting are original
  formalizations (no internal theorem numbers from [LiMicciancioRaykovaSchultzWu2024] are claimed);
  growing database/query families and honest-party runtime certificates remain tracked under
  `#12909`.

## References

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### 1. Zero-Hint HintlessPIR `OfflineOnlineCPIR` Definition -/

/-- Parameter record `HintlessPIRParams` at security parameter `κ` for fixed `(r, c, B)` and
parameter schedules `(n, w, m, Q)`. -/
abbrev hintlessParams (n w m Q : ℕ → ℕ) (r c B : ℕ) (κ : ℕ) : HintlessPIRParams :=
  { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ }

/-- Scaled-parameter zero-hint HintlessPIR instantiated as an `OfflineOnlineCPIR` protocol on a
single shared sampler:
* `CRS`: public `c × n κ` matrix `A` over `ZMod (2 ^ w κ)` (`LWE.sampleMatrix`).
* `clientSetup`: empty (`0` setup upload bits).
* `serverPreprocess`: deterministically precomputes and caches `H = simplePIRHint D A` inside
  `ServerState` and sends `hintWire = []` (`0` offline hint bits).
* `query`: draws `s ← LWE.sampleVector (n κ) (w κ)` (lifted via centered `valMinAbs`, giving
  `|s_int k| ≤ 2 ^ w κ / 2`), `e ← replicateFin c (sampleCenteredBinomial (η κ))`, uniform RLWE
  secret `s_r`, uniform RLWE mask `A_r`, and centered-binomial RLWE noise `e_r` with parameter
  `η_rlwe κ`, then serializes `hintlessQuery` via `serializeHintlessQueryFixed`.
* `answer` / `reconstruct`: decode fixed-width wires, evaluate the server-cached hint homomorphic
  product via `hintlessAnswerOfHint`, and reconstruct via `hintlessDecode`. -/
@[expose] noncomputable def hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) : OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  CRS κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))
  ClientSetupState _ := Unit
  ServerState κ := _root_.Matrix (Fin r) (Fin (n κ)) (ZMod (2 ^ w κ))
  ClientState κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))
  QueryState κ := Negacyclic (ZMod (Q κ)) (2 ^ m κ)
  sampleCRS κ := LWE.sampleMatrix c (n κ) (w κ)
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ D A _ := (simplePIRHint D A, [])
  clientInit _ _ A _ := A
  query κ A idx := do
    let P := hintlessParams n w m Q r c B κ
    let s ← LWE.sampleVector (n κ) (w κ)
    let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
    let s_r ← ProbComp.uniform (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ))
    let A_r ← ProbComp.uniform (_root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    let e_r ← OracleComp.replicateFin (n κ)
      (OracleComp.replicateFin (2 ^ m κ) (ProbComp.sampleCenteredBinomial (η_rlwe κ)))
    let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
      (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
      (fun k => Negacyclic.ofCoeffs (e_r k))
    return (A, Negacyclic.ofCoeffs (s_r 0), serializeHintlessQueryFixed q)
  answer κ D H qWord :=
    let P := hintlessParams n w m Q r c B κ
    let q := deserializeHintlessQueryFixed P qWord
    (H, serializeHintlessAnswerFixed (hintlessAnswerOfHint P D H q))
  reconstruct κ idx _ s_rlwe aWord :=
    hintlessDecode (hintlessParams n w m Q r c B κ) s_rlwe
      (deserializeHintlessAnswerFixed (hintlessParams n w m Q r c B κ) aWord) idx.1

/-! ### 2. Concrete Wire Communication Bounds -/

/-- `hintlessPIROfflineOnline` sends `0` client-to-server setup upload bits. -/
theorem hasSetupUploadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `hintlessPIROfflineOnline` sends `0` offline database-hint bits (the server caches
`simplePIRHint D A` locally and transmits `[]`, so `clientInit_db_indep_of_hintBound_zero`
applies). -/
theorem hasHintBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasHintBound 0 := by
  intro κ D crs cst0 setupWire _ _
  simp [hintlessPIROfflineOnline]

private theorem hintlessPIROfflineOnline_wireBounds (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasUploadBound numQueries
        (fun κ => hintlessUploadBits (hintlessParams n w m Q r c B κ)) ∧
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasDownloadBound numQueries
        (fun κ => hintlessDownloadBits (hintlessParams n w m Q r c B κ)) := by
  have htrace : ∀ κ D (is : Fin numQueries → Fin r × Fin c)
      (tr : ExecutionTrace (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries),
      tr ∈ (ProbComp.eval
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).runTrace κ D numQueries is)).support →
      ∀ k : Fin numQueries,
        (tr.queryWires k).length ≤ hintlessUploadBits (hintlessParams n w m Q r c B κ) ∧
          (tr.answerWires k).length ≤ hintlessDownloadBits (hintlessParams n w m Q r c B κ) := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨A, _, r1, _, st, hst, rfl⟩
    have hb := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (B_up := hintlessUploadBits (hintlessParams n w m Q r c B κ))
      (B_down := hintlessDownloadBits (hintlessParams n w m Q r c B κ))
      (fun _ _ _ _ _ _ _ qW hq => by
        simp only [hintlessPIROfflineOnline] at hq
        supp_cases hq with ⟨s, _, e, _, s_r, A_r, e_r, _, rfl, rfl, rfl⟩
        simp only [hintlessPIROfflineOnline, hintlessAnswerOfHint, serializeHintlessQueryFixed,
          serializeHintlessAnswerFixed, List.length_append, Cslib.Matrix.length_toBinary,
          length_serializeRLWECtVecFixed, hintlessUploadBits, hintlessDownloadBits, one_mul,
          le_refl, and_self])
      numQueries le_rfl st hst
    exact fun k => ⟨hb.1 k, hb.2 k⟩
  exact ⟨fun κ D is tr htr k => (htrace κ D is tr htr k).1,
    fun κ D is tr htr k => (htrace κ D is tr htr k).2⟩

/-- `hintlessPIROfflineOnline` uploads `hintlessUploadBits` bits per online query. -/
theorem hasUploadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasUploadBound numQueries
      (fun κ => hintlessUploadBits (hintlessParams n w m Q r c B κ)) :=
  (hintlessPIROfflineOnline_wireBounds n w η m Q η_rlwe r c B numQueries).1

/-- `hintlessPIROfflineOnline` downloads `hintlessDownloadBits` bits per online query. -/
theorem hasDownloadBound_hintlessPIROfflineOnline (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).HasDownloadBound numQueries
      (fun κ => hintlessDownloadBits (hintlessParams n w m Q r c B κ)) :=
  (hintlessPIROfflineOnline_wireBounds n w η m Q η_rlwe r c B numQueries).2

/-! ### 3. Unbounded-Query Exact Correctness -/

/-- **Unbounded-query zero-error correctness of `hintlessPIROfflineOnline`**: under pointwise outer
SimplePIR noise bound `2 * 2^B * (c * (2^B - 1) * η κ) < 2 ^ w κ` and inner RLWE noise bound
`2 * (2 ^ w κ * (n κ * 2 ^ m κ * (2 ^ w κ / 2) * η_rlwe κ) + (Q κ % 2 ^ w κ) * (n κ * (2 ^ w κ /
2) * (2 ^ w κ / 2))) < Q κ`, every supported `Q`-query execution reconstructs `D (is k)`. -/
theorem isCorrect_hintlessPIROfflineOnline {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {r c B : ℕ}
    (hBw : ∀ κ, B < w κ)
    (hLWE_noise : ∀ κ, 2 * 2 ^ B * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ)
    (hQ_noise : ∀ κ,
      2 * (2 ^ w κ * (n κ * 2 ^ m κ * (2 ^ w κ / 2) * η_rlwe κ) +
        (Q κ % 2 ^ w κ) * (n κ * (2 ^ w κ / 2) * (2 ^ w κ / 2))) < Q κ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).IsCorrect := by
  intro numQueries
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨A, _, r1, hr1, st, hst, rfl⟩
  simp only [hintlessPIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr1
  rcases Set.mem_singleton_iff.mp hr1 with rfl
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
    (Inv := fun _ cst sst => cst = A ∧ sst = simplePIRHint D A)
    ⟨rfl, rfl⟩
    (fun k hk cst sst qs ⟨hcst, hsst⟩ cst' qst qW hq => by
      rcases hcst with rfl
      rcases hsst with rfl
      simp only [hintlessPIROfflineOnline] at hq
      supp_cases hq with ⟨s, _, e, he, s_r, A_r, e_r, he_r, rfl, rfl, rfl⟩
      have heBound : ∀ u, (e u).natAbs ≤ η κ := fun u =>
        (ProbComp.mem_support_sampleCenteredBinomial_iff (η κ) (e u)).mp
          ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he u)
      have herBound : ∀ u t, |(Negacyclic.ofCoeffs (e_r u)).coeffs t| ≤ η_rlwe κ := by
        intro u t
        have hm : (e_r u t).natAbs ≤ η_rlwe κ :=
          (ProbComp.mem_support_sampleCenteredBinomial_iff (η_rlwe κ) (e_r u t)).mp
            ((ProbComp.mem_support_replicateFin_iff _ _ _).mp
              ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he_r u) t)
        rw [Negacyclic.coeffs_ofCoeffs, ← Int.natCast_natAbs]
        exact_mod_cast hm
      have hsBound : ∀ u, |(s u).valMinAbs| ≤ (2 ^ w κ / 2 : ℕ) := fun u => by
        rw [← Int.natCast_natAbs]
        exact_mod_cast ZMod.natAbs_valMinAbs_le (s u)
      dsimp only [hintlessPIROfflineOnline]
      rw [deserializeHintlessQueryFixed_serialize, deserializeHintlessAnswerFixed_serialize]
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      exact hintlessPIR_correct (hintlessParams n w m Q r c B κ) D cst s
        (fun u => (s u).valMinAbs) e (Negacyclic.ofCoeffs (s_r 0))
        (fun u => Negacyclic.ofCoeffs (A_r u 0)) (fun u => Negacyclic.ofCoeffs (e_r u))
        _ _ (η κ) (2 ^ w κ / 2) (η_rlwe κ) (hBw κ) heBound (fun u => ZMod.coe_valMinAbs (s u))
        hsBound herBound (hLWE_noise κ) (hQ_noise κ))
    numQueries le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

/-! ### 4. Concrete Two-Hybrid Adaptive `Q`-Query Privacy (Zero Circular Security) -/

/-- Centered-binomial single-polynomial RLWE error law over `Fin d → ZMod Q`. -/
@[expose] noncomputable def hintlessRLWEPolyNoise (d Q η_rlwe : ℕ) : PMF (Fin d → ZMod Q) :=
  (ProbComp.eval (OracleComp.replicateFin d (ProbComp.sampleCenteredBinomial η_rlwe))).map
    fun e t => (e t : ZMod Q)

/-- Product centered-binomial Module-LWE error law over `Fin n → Fin d → ZMod Q`. -/
@[expose] noncomputable def hintlessRLWEErrorLaw (n d Q η_rlwe : ℕ) [NeZero Q] :
    PMF (Fin n → Fin d → ZMod Q) :=
  PMF.pi fun _ : Fin n => hintlessRLWEPolyNoise d Q η_rlwe

private theorem eval_hintlessRLWEErrorLaw (n d Q η_rlwe : ℕ) [NeZero Q] :
    (ProbComp.eval (OracleComp.replicateFin n
      (OracleComp.replicateFin d (ProbComp.sampleCenteredBinomial η_rlwe)))).map
        (fun e k t => (e k t : ZMod Q)) =
      hintlessRLWEErrorLaw n d Q η_rlwe := by
  rw [hintlessRLWEErrorLaw]
  conv_rhs =>
    simp only [hintlessRLWEPolyNoise, ← ProbComp.eval_map]
    rw [← ProbComp.eval_replicateFin, ProbComp.eval_replicateFin_map_coords]

/-- Stateless per-query wire sampler for `hintlessPIROfflineOnline` on public matrix `A`. -/
@[expose] noncomputable def hintlessQueryWordLaw {r : ℕ} (n w η m Q η_rlwe c B : ℕ) [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    ProbComp (List Bool) := do
  let s ← LWE.sampleVector n w
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  let s_r ← ProbComp.uniform (Fin 1 → Fin (2 ^ m) → ZMod Q)
  let A_r ← ProbComp.uniform (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
  let e_r ← OracleComp.replicateFin n
    (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
  let P : HintlessPIRParams := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
  let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
    (Negacyclic.ofCoeffs (s_r 0)) (fun k => Negacyclic.ofCoeffs (A_r k 0))
    (fun k => Negacyclic.ofCoeffs (e_r k))
  return serializeHintlessQueryFixed q

/-- Generic index-independent query-wire simulator combining a uniform `c × w` LWE vector word
with an RLWE ciphertext-vector word sampled from `ctSamp`. -/
@[expose] noncomputable def hintlessSimOf (c w : ℕ) (ctSamp : ProbComp (List Bool)) :
    ProbComp (List Bool) := do
  let u ← LWE.sampleVector c w
  let ctW ← ctSamp
  return LWE.serializeSecret u ++ ctW

/-- Exact index-independent uniform query wire simulator for `hintlessPIROfflineOnline`. -/
@[expose] noncomputable def hintlessSimQueryWord (n w m Q c : ℕ) [NeZero Q] :
    ProbComp (List Bool) :=
  hintlessSimOf c w
    ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
      ProbComp.uniform ((Fin n → Fin (2 ^ m) → ZMod Q) × (Fin n → Fin (2 ^ m) → ZMod Q)))

private theorem hintlessPIROfflineOnline_stateless (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ : ℕ) :
    ∀ (crs : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).CRS κ)
      (cst0 : (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).ClientSetupState κ)
      (_setupWire hintWire : List Bool) (idx : Fin r × Fin c),
      let cst :=
        (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).clientInit κ cst0 crs hintWire
      (ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).query κ cst idx)).map
          (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B crs
          idx)).map (fun qW => (cst, qW)) := by
  intro crs cst0 _setupWire hintWire idx
  simp [hintlessPIROfflineOnline, hintlessQueryWordLaw, hintlessParams, pmf_norm]

private theorem hintlessQueryWordLaw_eq_moduleLWE {r : ℕ} (n w η m Q η_rlwe c B : ℕ) [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    hintlessQueryWordLaw n w η m Q η_rlwe c B A idx = (do
      let s ← LWE.sampleVector n w
      let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
      let s_r ← ProbComp.uniform (Fin 1 → Fin (2 ^ m) → ZMod Q)
      let A_r ← ProbComp.uniform (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))
      let e_r ← OracleComp.replicateFin n
        (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
      return serializeHintlessQueryFixed
        (P := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q })
        ⟨simplePIROnlineQuery B A s e idx.2,
          moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs)
            (A_r, ModuleLWE.sample A_r s_r fun k t => (e_r k t : ZMod Q))⟩) := by
  simp only [hintlessQueryWordLaw]
  congr 1 with s
  congr 1 with e
  congr 1 with s_r
  congr 1 with A_r
  congr 1 with e_r
  have hct := hintlessQuery_ctS_eq_moduleLWEPairOf
    { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
    A s (fun k => (s k).valMinAbs) e idx.2 s_r A_r e_r
  refine congrArg (fun q => pure (serializeHintlessQueryFixed q)) ?_
  cases hq : hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
      A s (fun k => (s k).valMinAbs) e idx.2 (Negacyclic.ofCoeffs (s_r 0))
      (fun k => Negacyclic.ofCoeffs (A_r k 0)) (fun k => Negacyclic.ofCoeffs (e_r k)) with
  | mk qv ct =>
    have hqv : qv = simplePIROnlineQuery B A s e idx.2 := congrArg HintlessQuery.qVec hq.symm
    have hct' := hct
    simp only [hq] at hct'
    subst hqv
    subst hct'
    rfl

/-- Parameterized intermediate hybrid game at slot `t` using uniform RLWE ciphertexts `ctSamp` and
real LWE query `A *ᵥ s + e + Δ · e_{j*}`. -/
@[expose] noncomputable def hintlessStepMidGame (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool)) (ctSamp : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) : Game := ProbComp.eval do
  let A ← LWE.sampleMatrix c (n κ) (w κ)
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let s ← LWE.sampleVector (n κ) (w κ)
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
  let ctW ← ctSamp
  let q_t := LWE.serializeSecret (simplePIROnlineQuery B A s e idx_t.2) ++ ctW
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

/-- Parameterized Module-LWE single-slot hybrid distinguisher for slot `t`. -/
@[expose] noncomputable def hintlessStepMLWEDist (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries)
    (A_r : _root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    (b_r : Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) : ProbComp Bool := do
  let A ← LWE.sampleMatrix c (n κ) (w κ)
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let s ← LWE.sampleVector (n κ) (w κ)
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
  let q_t := serializeHintlessQueryFixed
    (P := { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ })
    ⟨simplePIROnlineQuery B A s e idx_t.2,
      moduleLWEPairToRLWECtVecOf (w κ) (fun k => (s k).valMinAbs) (A_r, b_r)⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

/-- Parameterized LWE single-slot hybrid distinguisher for slot `t`. -/
@[expose] noncomputable def hintlessStepLWEDist (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ)
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool)) (ctSamp : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (b : Fin c → ZMod (2 ^ w κ)) : ProbComp Bool := do
  let hist ← OfflineOnlineCPIR.runIdealLoop sim t.val
  let idx_t := strat.choose t A [] [] hist
  let ctW ← ctSamp
  let q_t := LWE.serializeSecret (b + fun k => if k = idx_t.2 then lweBlockScale (w κ) B else 0) ++
    ctW
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat
    (qLawTail A) (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩

private theorem eval_hintless_step_mlweReal {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ} {D : Fin r × Fin c → Fin (2 ^ B)}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) (fun _ => sim)
        Adv t false =
      ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) sim Adv t) := by
  simp only [OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, ModuleLWE.realGame,
    ModuleLWE.eval_realExperiment, ← eval_hintlessRLWEErrorLaw, hintlessStepMLWEDist,
    Bool.false_eq_true, ↓reduceIte, pmf_norm, LWE.eval_sampleMatrix]
  pmf_swap
  rw [hintlessQueryWordLaw_eq_moduleLWE]
  simp only [pmf_norm, ProbComp.eval_uniform]
  pmf_swap

private theorem eval_hintlessStepMidGame_eq_mlweRandom {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    hintlessStepMidGame n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim
        ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
          ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
            (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t =
      ModuleLWE.randomGame (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
        qLawTail sim Adv t) := by
  rw [ModuleLWE.randomGame_eq]
  simp only [hintlessStepMidGame, hintlessStepMLWEDist, serializeHintlessQueryFixed,
    pmf_norm, ProbComp.eval_uniform]
  pmf_swap
  rename_i A hist s e
  have hu := congrArg (fun μ => μ.bind fun ctS =>
    (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix
      (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat (qLawTail A)
      (t.val + 1) (numQueries - (t.val + 1)) (by omega)
      (Fin.snoc hist (LWE.serializeSecret (simplePIROnlineQuery B A s e
        (strat.choose t A [] [] hist).2) ++ serializeRLWECtVecFixed ctS)))).bind
      fun qs => ProbComp.eval (Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩))
    (moduleLWEPairToRLWECtVecOf_uniform_eq (d := 2 ^ m κ) (Q := Q κ) (w κ)
      (fun k => (s k).valMinAbs))
  rw [uniformRLWECtVecLaw, PMF.bind_map, PMF.bind_map] at hu
  exact hu.symm

private theorem eval_hintlessStepMidGame_eq_lweReal {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim ctSamp : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    hintlessStepMidGame n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim ctSamp Adv t =
      LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim ctSamp Adv
          t) := by
  simp only [hintlessStepMidGame, LWE.realGame, LWE.eval_realExperiment, hintlessStepLWEDist,
    ← LWE.eval_errorVector_mod c (w κ) (η κ), LWE.eval_sampleMatrix, LWE.eval_sampleVector,
    simplePIROnlineQuery, pmf_norm]
  pmf_swap

private theorem eval_hintless_step_lweRandom {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ} {D : Fin r × Fin c → Fin (2 ^ B)}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    {qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool)}
    (ctSamp : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
        qLawTail (fun _ => hintlessSimOf c (w κ) ctSamp) Adv t true =
      LWE.randomGame (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat
        qLawTail (hintlessSimOf c (w κ) ctSamp) ctSamp Adv t) := by
  simp only [OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, LWE.randomGame,
    LWE.eval_randomExperiment, hintlessSimOf, hintlessStepLWEDist, ↓reduceIte, pmf_norm,
    LWE.eval_sampleMatrix, LWE.eval_sampleVector]
  refine congrArg (PMF.bind _) (funext fun A => ?_)
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun hist => ?_)
  let shift : Fin c → ZMod (2 ^ w κ) :=
    fun k => if k = (strat.choose t A [] [] hist).2 then lweBlockScale (w κ) B else 0
  exact (PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift) fun u =>
    (ProbComp.eval ctSamp).bind fun ctW =>
      (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix
        (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) A [] [] strat (qLawTail A)
        (t.val + 1) (numQueries - (t.val + 1)) (by omega)
        (Fin.snoc hist (LWE.serializeSecret u ++ ctW)))).bind fun qs =>
          ProbComp.eval (Adv ⟨A, [], [], fun k => qs (Fin.cast (by omega) k)⟩)).symm

private theorem hintlessPIROfflineOnline_step_advantage_le (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    Game.advantage
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t false)
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t true) ≤
      ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t) +
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c)
          ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
            ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
              (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t) := by
  let ctSamp := (serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
    ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
      (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
  let mid := hintlessStepMidGame n w η m Q η_rlwe r c B κ numQueries strat
    (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
    (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) ctSamp Adv t
  rw [eval_hintless_step_mlweReal, hintlessSimQueryWord, eval_hintless_step_lweRandom]
  game_trans [mid] using
    [by dsimp only [mid]; rw [eval_hintlessStepMidGame_eq_mlweRandom],
     by dsimp only [mid]; rw [eval_hintlessStepMidGame_eq_lweReal]]
  exact le_rfl

/-- Concrete `2 * Q`-term ideal-view adaptive privacy bound for `hintlessPIROfflineOnline`
(zero circular security): bounds the distinguishing advantage against `idealMultiQueryView` by
`∑ t : Fin numQueries, (ModuleLWE.advantage ... + LWE.advantage ...)`. -/
theorem hintlessPIROfflineOnline_ideal_advantage_le (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool) :
    Game.advantage
        ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryServerView
          κ D numQueries strat)).bind fun v => ProbComp.eval (Adv v))
        ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).idealMultiQueryView
          κ D numQueries (fun _ => hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c))).bind
          fun v => ProbComp.eval (Adv v)) ≤
      ∑ t : Fin numQueries,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t) +
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c)
            ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
              ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
                (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t)) :=
  (OfflineOnlineCPIR.multiQueryAdvantage_ideal_le_sum
    (hintlessPIROfflineOnline_stateless n w η m Q η_rlwe r c B κ)).trans
    (Finset.sum_le_sum fun t _ =>
      hintlessPIROfflineOnline_step_advantage_le n w η m Q η_rlwe r c B κ numQueries D strat Adv t)

/-- Concrete `numQueries`-query adaptive privacy bound for `hintlessPIROfflineOnline` (zero
circular security): bounds `multiQueryAdvantage` by the `2 * numQueries`-term
`ModuleLWE.advantage + LWE.advantage` sum for `strat₀` plus the corresponding sum for `strat₁`. -/
theorem hintlessPIROfflineOnline_multiQueryAdvantage_le (n w η m Q η_rlwe : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (r c B κ numQueries : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (strat₀ strat₁ :
      AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryAdvantage κ D numQueries
        strat₀ strat₁ Adv ≤
      (∑ t : Fin numQueries,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat₀
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t) +
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat₀
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c)
            ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
              ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
                (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t))) +
      (∑ t : Fin numQueries,
        (ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat₁
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c) Adv t) +
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat₁
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c)
            ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
              ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
                (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t))) := by
  unfold OfflineOnlineCPIR.multiQueryAdvantage
  refine (Game.advantage_triangle _
    ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).idealMultiQueryView
      κ D numQueries (fun _ => hintlessSimQueryWord (n κ) (w κ) (m κ) (Q κ) c))).bind
      fun v => ProbComp.eval (Adv v)) _).trans
    (add_le_add
      (hintlessPIROfflineOnline_ideal_advantage_le n w η m Q η_rlwe r c B κ numQueries D strat₀ Adv)
      ?_)
  rw [Game.advantage_comm]
  exact hintlessPIROfflineOnline_ideal_advantage_le n w η m Q η_rlwe r c B κ numQueries D strat₁ Adv

/-! ### 5. Asymptotic Uniform Strict-PPT Multi-Query Adaptive Privacy -/

/-- Encode a pair of `n × d` natural residue coefficient lists into fixed-width
`serializeRLWECtVecFixed` bit layout (`2 * n * d * Q.size` bits). -/
@[expose] def encodeRLWEPairList (n Q : ℕ) (aList bList : List (List ℕ)) : List Bool :=
  (List.range n).flatMap fun k =>
    ((aList.getD k []).flatMap (Cslib.BitString.lowBits Q.size)) ++
      ((bList.getD k []).flatMap (Cslib.BitString.lowBits Q.size))

/-- `encodeRLWEPairList` matches `serializeRLWECtVecFixed (rlweCtVecOfCoeffs p)`. -/
theorem encodeRLWEPairList_eq_serialize {n d Q : ℕ}
    (p : (Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    encodeRLWEPairList n Q
        (List.ofFn fun k => List.ofFn fun t => (p.1 k t).val)
        (List.ofFn fun k => List.ofFn fun t => (p.2 k t).val) =
      serializeRLWECtVecFixed (rlweCtVecOfCoeffs p) := by
  simp only [encodeRLWEPairList, serializeRLWECtVecFixed, rlweCtVecOfCoeffs, List.flatMap_def,
    List.map_range_eq_ofFn, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.getD_some,
    List.map_ofFn, Function.comp_def]

/-- Uniform strict-PPT sampler producing `2 * n * d` approximate uniform residues modulo `Q` via
`ProbComp.sampleModNat (Q.size + prec) Q` in `serializeRLWECtVecFixed` wire format. -/
@[expose] noncomputable def sampleApproxRLWECtVecFixed (n d Q prec : ℕ) : ProbComp (List Bool) := do
  let row := OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q)
  let aList ← OracleComp.replicate n row
  let bList ← OracleComp.replicate n row
  return encodeRLWEPairList n Q aList bList

private theorem closeTo_uniform_sampleModNat_residue (Q prec : ℕ) [NeZero Q] :
    CloseTo (PMF.uniformOfFintype (ZMod Q))
      ((ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q))
      ((1 : ℝ≥0∞) / 2 ^ prec) :=
  (closeTo_uniform_sampleModNat (Q.size + prec) Q).mono <| by
    rw [pow_add, mul_comm (2 ^ Q.size), ← ENNReal.mul_div_mul_right 1 (2 ^ prec)
      (show (2 : ℝ≥0∞) ^ Q.size ≠ 0 by positivity) (by finiteness), one_mul]
    exact ENNReal.div_le_div_right (by exact_mod_cast (Nat.lt_size_self Q).le) _

private theorem closeTo_exact_approxRLWECtVecFixed (n d Q prec : ℕ) [NeZero Q] :
    CloseTo
      ((uniformRLWECtVecLaw n d Q).map serializeRLWECtVecFixed)
      (ProbComp.eval (sampleApproxRLWECtVecFixed n d Q prec))
      ((((2 * n * d : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) : ℝ≥0∞) := by
  let coeffLaw : PMF (ZMod Q) :=
    (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q)
  have hmat := ((closeTo_uniform_sampleModNat_residue Q prec).iid d).iid n
  simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype] at hmat
  have hrep := ProbComp.eval_replicateFin_map
    (ProbComp.eval_replicateFin_map (ProbComp.eval_sampleModNat_eq_map_val (Q.size + prec) Q) d) n
  simp only [ProbComp.eval_replicateFin, ProbComp.eval_map] at hrep
  let encArr : (Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q) → List Bool := fun p =>
    encodeRLWEPairList n Q
      (List.ofFn fun k => List.ofFn fun t => (p.1 k t).val)
      (List.ofFn fun k => List.ofFn fun t => (p.2 k t).val)
  rw [show (uniformRLWECtVecLaw n d Q).map serializeRLWECtVecFixed =
      (PMF.uniformOfFintype ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))).map encArr by
        rw [uniformRLWECtVecLaw, PMF.map_comp]
        exact congrArg (fun f => PMF.map f
          (PMF.uniformOfFintype ((Fin n → Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q))))
          (funext encodeRLWEPairList_eq_serialize).symm,
    show ProbComp.eval (sampleApproxRLWECtVecFixed n d Q prec) =
      ((PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).bind fun a =>
        (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin d => coeffLaw).map fun b => (a, b)).map
        encArr by
        unfold sampleApproxRLWECtVecFixed
        simp only [pmf_norm, PMF.map, hrep, coeffLaw, encArr],
    ← PMF.uniformOfFintype_prod]
  refine ((hmat.bind fun _ _ => hmat.map _).map encArr).mono ?_
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  simp only [div_eq_mul_inv, one_mul]
  ring_nf
  rfl

/-- Canonical word encoding for lists of unsigned-residue coefficient lists representing RLWE
polynomial vectors. -/
abbrev encRLWENatPolyList : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Canonical word encoding for lists of centered integer coefficient lists representing RLWE error
polynomial vectors. -/
abbrev encRLWEIntPolyList : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- `encodeRLWEPairList` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_encodeRLWEPairList {α : Type} {input : α ↪ List Bool}
    {n Q : α → ℕ} {aList bList : α → List (List ℕ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (ha : ComputableInPolyTime aList input encRLWENatPolyList)
    (hb : ComputableInPolyTime bList input encRLWENatPolyList) :
    ComputableInPolyTime
      (fun a => encodeRLWEPairList (n a) (Q a) (aList a) (bList a)) input encBits := by
  unfold encodeRLWEPairList
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp hn) ?_
  have hQsize : ComputableInPolyTime (fun p : α × ℕ => (Q p.1).size)
      (encProd input encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp (hQ.comp (ComputableInPolyTime.fst _ _))
  have haEntry : ComputableInPolyTime (fun p : α × ℕ => (aList p.1).getD p.2 [])
      (encProd input encUnary) (encList encNat) := by
    have _ := ha.comp (ComputableInPolyTime.fst input encUnary)
    realize_ppt
  have hbEntry : ComputableInPolyTime (fun p : α × ℕ => (bList p.1).getD p.2 [])
      (encProd input encUnary) (encList encNat) := by
    have _ := hb.comp (ComputableInPolyTime.fst input encUnary)
    realize_ppt
  have hpart (l : α × ℕ → List ℕ)
      (hl : ComputableInPolyTime l (encProd input encUnary) (encList encNat)) :
      ComputableInPolyTime (fun p : α × ℕ => (l p).flatMap (Cslib.BitString.lowBits (Q p.1).size))
        (encProd input encUnary) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput hl
      (ComputableInPolyTime.bitsLow (hQsize.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.bitsAppend (hpart _ haEntry) (hpart _ hbEntry)

/-- `sampleApproxRLWECtVecFixed` is uniform strict-PPT. -/
theorem isPPTOn_sampleApproxRLWECtVecFixed {n d Q : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => sampleApproxRLWECtVecFixed (n κ) (d κ) (Q κ) κ) := by
  have hsample : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)) :=
    isPPTOn_sampleModNat (by polytime) hQ
  realize_ppt [sampleApproxRLWECtVecFixed]

/-- Approximate index-independent query-wire simulator replacing exact RLWE uniform sampling with
`sampleApproxRLWECtVecFixed` so the simulator is uniform strict-PPT. -/
@[expose] noncomputable def hintlessApproxSimQueryWord (n w m Q c κ : ℕ) : ProbComp (List Bool) :=
  hintlessSimOf c w (sampleApproxRLWECtVecFixed n (2 ^ m) Q κ)

/-- Uniform strict-PPT simulator matching `hintlessApproxSimQueryWord`. -/
@[expose] noncomputable def hintlessSimQueryWordSamp (n w m Q c κ : ℕ) : ProbComp (List Bool) := do
  let uWord ← BitString.sampleList (c * w)
  let ctWord ← sampleApproxRLWECtVecFixed n (2 ^ m) Q κ
  return uWord ++ ctWord

/-- `hintlessSimQueryWordSamp` has the exact law of `hintlessApproxSimQueryWord`. -/
theorem eval_hintlessSimQueryWordSamp_eq (n w m Q c κ : ℕ) :
    ProbComp.eval (hintlessSimQueryWordSamp n w m Q c κ) =
      ProbComp.eval (hintlessApproxSimQueryWord n w m Q c κ) := by
  simp only [hintlessSimQueryWordSamp, hintlessApproxSimQueryWord, hintlessSimOf,
    BitString.eval_sampleList, LWE.eval_sampleVector, ← map_toBinary_rowVec_uniform c w,
    pmf_norm]

/-- `hintlessSimQueryWordSamp` is uniform strict-PPT. -/
theorem isPPT_hintlessSimQueryWordSamp {n w m Q : ℕ → ℕ} (c : ℕ)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat) :
    IsPPTOn encUnary encBits (fun κ => hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ) := by
  have hu : IsPPTOn encUnary encBits (fun κ => BitString.sampleList (c * w κ)) :=
    ComputableInPolyTime.sampleList (by realize_ppt)
  have hct := isPPTOn_sampleApproxRLWECtVecFixed hn hd hQ
  realize_ppt [hintlessSimQueryWordSamp]

/-- Centered LWE shift added to coefficient `t` of slot `k` of a Module-LWE sample modulo `Q`. -/
@[expose] def rlweCtEntryShift (n w Q : ℕ) (sWord : List Bool) (k t cur : ℕ) : ℕ :=
  if decide (t = 0) then
    let sk := Cslib.Matrix.binaryEntry n w sWord 0 k
    let sInt : ℤ := if decide (2 * sk ≤ 2 ^ w) then (sk : ℤ) else (sk : ℤ) - (2 ^ w : ℤ)
    (((cur : ℤ) + ((Q / 2 ^ w : ℕ) : ℤ) * sInt) % (Q : ℤ)).toNat
  else cur

/-- Extract `serializeRLWECtVecFixed (moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs) p)`
from `LWE.serializeSecret s` and `ModuleLWE.encodeSample p`. -/
@[expose] def extractCenteredRLWECtVecFixed (n d w Q : ℕ) (sWord rlweWord : List Bool) :
    List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode rlweWord
  let mat := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  (List.range n).flatMap fun k =>
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size ((mat.getD (k * d + t) []).getD 0 0)) ++
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size
        (rlweCtEntryShift n w Q sWord k t (p.2.getD (k * d + t) 0)))

/-- `extractCenteredRLWECtVecFixed` matches `serializeRLWECtVecFixed ∘ moduleLWEPairToRLWECtVecOf`
under centered `valMinAbs` lifting. -/
theorem extractCenteredRLWECtVecFixed_encodeSample {n d w Q : ℕ} [NeZero Q] (hd : d ≠ 0)
    (s : Fin n → ZMod (2 ^ w))
    (p : _root_.Matrix (Fin n) (Fin 1) (Fin d → ZMod Q) × (Fin n → Fin d → ZMod Q)) :
    extractCenteredRLWECtVecFixed n d w Q (LWE.serializeSecret s) (ModuleLWE.encodeSample p) =
      serializeRLWECtVecFixed (moduleLWEPairToRLWECtVecOf w (fun k => (s k).valMinAbs) p) := by
  rcases p with ⟨A, b⟩
  have hpos : 0 < d := Nat.pos_of_ne_zero hd
  have hfinIdx (k t : ℕ) (hk : k < n) (ht : t < d) :
      ∃ hidx : k * d + t < n * d,
        (⟨k * d + t, hidx⟩ : Fin (n * d)) = finProdFinEquiv (⟨k, hk⟩, ⟨t, ht⟩) :=
    ⟨by have : (k + 1) * d ≤ n * d := Nat.mul_le_mul_right d hk; nlinarith,
      by ext; simp [finProdFinEquiv]; ring⟩
  unfold extractCenteredRLWECtVecFixed ModuleLWE.encodeSample ModuleSIS.encodeMatrix
    SIS.encodeMatrix
  simp only [Decoder.decode_enc, List.flatMap_def, List.map_range_eq_ofFn,
    serializeRLWECtVecFixed, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    obtain ⟨hidx, hp⟩ := hfinIdx k t k.isLt t.isLt
    have h0 : 0 < 1 * d := by omega
    have hc : (⟨0, h0⟩ : Fin (1 * d)) = finProdFinEquiv (0, ⟨0, hpos⟩) := by
      ext; simp [finProdFinEquiv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, dite_eq_left h0,
      Option.getD_some, moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs]
    change Cslib.BitString.lowBits Q.size (expandModuleMatrix A ⟨k.val * d + t.val, hidx⟩
      ⟨0, h0⟩).val = _
    rw [hp, hc, expandModuleMatrix_apply]
    simp [rotMatrix, show (⟨0, hpos⟩ : Fin d) ≤ t from Nat.zero_le t.val]
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    obtain ⟨hidx, hp⟩ := hfinIdx k t k.isLt t.isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hidx, Option.getD_some,
      flattenPolyVec_apply, hp]
    refine congrArg (Cslib.BitString.lowBits Q.size) ?_
    have hsk : Cslib.Matrix.binaryEntry n w (LWE.serializeSecret s) 0 k.val = (s k).val := by
      have hcast : ((Cslib.Matrix.binaryEntry n w (LWE.serializeSecret s) 0 k.val : ℕ) :
          ZMod (2 ^ w)) = s k := by
        simpa [LWE.serializeSecret] using Cslib.Matrix.binaryEntry_toBinary
          (fun (_ : Fin 1) => s : _root_.Matrix (Fin 1) (Fin n) (ZMod (2 ^ w))) 0 k
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Cslib.Matrix.binaryEntry_lt n w _ 0 k.val)] at hval
    have hsInt : (if decide (2 * (s k).val ≤ 2 ^ w) then ((s k).val : ℤ)
        else ((s k).val : ℤ) - (2 ^ w : ℤ)) = (s k).valMinAbs := by
      have : NeZero (2 ^ w) := ⟨(Nat.two_pow_pos w).ne'⟩
      rw [ZMod.valMinAbs_def_pos]
      have hle : (2 * (s k).val ≤ 2 ^ w) ↔ (s k).val ≤ 2 ^ w / 2 := by omega
      simp only [hle, decide_eq_true_eq]
      split_ifs <;> rfl
    by_cases ht0 : t.val = 0
    · have ht : t = ⟨0, hpos⟩ := Fin.ext ht0
      subst ht
      simp only [rlweCtEntryShift, decide_true, ↓reduceIte, hsk, hsInt,
        moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs]
      let z : ℤ := ((b k ⟨0, hpos⟩).val : ℤ) + ((Q / 2 ^ w : ℕ) : ℤ) * (s k).valMinAbs
      have hnn : 0 ≤ z % (Q : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne Q))
      have hlt : (z % (Q : ℤ)).toNat < Q :=
        Int.ofNat_lt.mp (by
          rw [Int.toNat_of_nonneg hnn]
          exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (NeZero.pos Q)))
      have hZ : ((z % (Q : ℤ)).toNat : ZMod Q) =
          b k ⟨0, hpos⟩ + ((Q / 2 ^ w : ℕ) : ZMod Q) * ((s k).valMinAbs : ZMod Q) := by
        rw [← Int.cast_natCast (R := ZMod Q), Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
        simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hval := congrArg ZMod.val hZ
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    · simp only [rlweCtEntryShift, ht0, decide_false, Bool.false_eq_true, ↓reduceIte,
        moduleLWEPairToRLWECtVecOf, Negacyclic.coeffs_ofCoeffs, add_zero]

/-- `rlweCtEntryShift` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_rlweCtEntryShift {α : Type} {input : α ↪ List Bool}
    {n w Q k t cur : α → ℕ} {sWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hcur : ComputableInPolyTime cur input encNat) :
    ComputableInPolyTime
      (fun a => rlweCtEntryShift (n a) (w a) (Q a) (sWord a) (k a) (t a) (cur a))
      input encNat := by
  have hsk : ComputableInPolyTime
      (fun a => Cslib.Matrix.binaryEntry (n a) (w a) (sWord a) 0 (k a)) input encNat := by
    polytime
  have hsInt : ComputableInPolyTime
      (fun a =>
        let sk := Cslib.Matrix.binaryEntry (n a) (w a) (sWord a) 0 (k a)
        if decide (2 * sk ≤ 2 ^ w a) then (sk : ℤ) else (sk : ℤ) - (2 ^ w a : ℤ))
      input encIntBin := by
    have _ := hsk; polytime
  have hdiv : ComputableInPolyTime (fun a => Q a / 2 ^ w a) input encNat :=
    ComputableInPolyTime.binary_div' hQ (ComputableInPolyTime.binary_two_pow.comp hw)
  have hnum : ComputableInPolyTime
      (fun a => (cur a : ℤ) + ((Q a / 2 ^ w a : ℕ) : ℤ) *
        (let sk := Cslib.Matrix.binaryEntry (n a) (w a) (sWord a) 0 (k a)
         if decide (2 * sk ≤ 2 ^ w a) then (sk : ℤ) else (sk : ℤ) - (2 ^ w a : ℤ)))
      input encIntBin :=
    ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_natCast.comp hcur)
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_natCast.comp hdiv) hsInt)
  have hmod : ComputableInPolyTime
      (fun a => (((cur a : ℤ) + ((Q a / 2 ^ w a : ℕ) : ℤ) *
        (let sk := Cslib.Matrix.binaryEntry (n a) (w a) (sWord a) 0 (k a)
         if decide (2 * sk ≤ 2 ^ w a) then (sk : ℤ) else (sk : ℤ) - (2 ^ w a : ℤ))) %
        (Q a : ℤ)).toNat)
      input encNat :=
    ComputableInPolyTime.intBin_emodNat' hnum hQ
  have ht0 := ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)
  exact (ht0.ite' hmod hcur).of_enc_eq fun a => congrArg encNat (by
    by_cases h : t a = 0 <;> simp [rlweCtEntryShift, h])

/-- `extractCenteredRLWECtVecFixed` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractCenteredRLWECtVecFixed {α : Type}
    {input : α ↪ List Bool} {n d w Q : α → ℕ} {sWord rlweWord : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (hrlwe : ComputableInPolyTime rlweWord input encBits) :
    ComputableInPolyTime
      (fun a => extractCenteredRLWECtVecFixed (n a) (d a) (w a) (Q a) (sWord a) (rlweWord a))
      input encBits := by
  have hdec1 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime
  have hdecMat := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  unfold extractCenteredRLWECtVecFixed
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp hn) ?_
  have h1 := ComputableInPolyTime.fst input encUnary
  have h11 := h1.comp (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
  have hd1 := hd.comp h1
  have hQ1 := hQ.comp h1
  have hQsize1 : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => (Q x.1.1).size)
      (encProd (encProd input encUnary) encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp (hQ.comp h11)
  have hmask : ComputableInPolyTime
      (fun p : α × ℕ => (List.range (d p.1)).flatMap fun t =>
        Cslib.BitString.lowBits (Q p.1).size
          ((((Decoder.list (Decoder.list Decoder.nat)).decode
            ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
              (rlweWord p.1)).1).getD (p.2 * d p.1 + t) []).getD 0 0))
      (encProd input encUnary) encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp hd1) ?_
    refine ComputableInPolyTime.bitsLow hQsize1 ?_
    have _ := hrlwe.comp h11
    have _ := hd.comp h11
    polytime
  have hbody : ComputableInPolyTime
      (fun p : α × ℕ => (List.range (d p.1)).flatMap fun t =>
        Cslib.BitString.lowBits (Q p.1).size
          (rlweCtEntryShift (n p.1) (w p.1) (Q p.1) (sWord p.1) p.2 t
            (((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
              (rlweWord p.1)).2.getD (p.2 * d p.1 + t) 0)))
      (encProd input encUnary) encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp hd1) ?_
    refine ComputableInPolyTime.bitsLow hQsize1 ?_
    have _ := hn.comp h11
    have _ := hw.comp h11
    have _ := hQ.comp h11
    have _ := hsWord.comp h11
    have _ := hrlwe.comp h11
    have _ := hd.comp h11
    polytime
  exact ComputableInPolyTime.bitsAppend hmask hbody

/-- Executable coefficient `t` of the HintlessPIR RLWE ciphertext body:
`rotMatrix A_r *ᵥ s_r + e_r + Δ_Q · s_int` modulo `Q`. -/
@[expose] def negacyclicMulBodyEntry (d w Q : ℕ) (aList sList : List ℕ) (erList : List ℤ)
    (sInt : ℤ) (t : ℕ) : ℕ :=
  let conv : ℤ := ((List.range d).map fun j =>
    let bj : ℤ := (sList.getD j 0 : ℤ)
    if decide (j ≤ t) then (aList.getD (t - j) 0 : ℤ) * bj
    else -((aList.getD (d + t - j) 0 : ℤ) * bj)).sum
  ((conv + erList.getD t 0 +
    if decide (t = 0) then ((Q / 2 ^ w : ℕ) : ℤ) * sInt else 0) % (Q : ℤ)).toNat

/-- Executable fixed-width RLWE ciphertext serialization for HintlessPIR query `s` under
`(srList, ArList, erList)`. -/
@[expose] def computeCenteredRLWECtVecFixed (n d w Q : ℕ) (sWord : List Bool)
    (srList : List ℕ) (ArList : List (List ℕ)) (erList : List (List ℤ)) : List Bool :=
  (List.range n).flatMap fun k =>
    let sk := Cslib.Matrix.binaryEntry n w sWord 0 k
    let sInt : ℤ := if decide (2 * sk ≤ 2 ^ w) then (sk : ℤ) else (sk : ℤ) - (2 ^ w : ℤ)
    let ak := ArList.getD k []
    let ek := erList.getD k []
    ((List.range d).flatMap fun t => Cslib.BitString.lowBits Q.size (ak.getD t 0 % Q)) ++
    ((List.range d).flatMap fun t =>
      Cslib.BitString.lowBits Q.size (negacyclicMulBodyEntry d w Q ak srList ek sInt t))

/-- Executable fixed-width HintlessPIR query generator combining `computeSimplePIRQueryWord` and
`computeCenteredRLWECtVecFixed`. -/
@[expose] def computeHintlessQueryWord (n w m Q c B j : ℕ) (crsWord sWord : List Bool)
    (eList : List ℤ) (srList : List ℕ) (ArList : List (List ℕ)) (erList : List (List ℤ)) :
    List Bool :=
  computeSimplePIRQueryWord n w c B j crsWord sWord eList ++
    computeCenteredRLWECtVecFixed n (2 ^ m) w Q sWord srList ArList erList

/-- `computeHintlessQueryWord` matches `serializeHintlessQueryFixed (hintlessQuery ...)`. -/
theorem computeHintlessQueryWord_eq {r c B n w m Q : ℕ} [NeZero Q]
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (sWord : List Bool)
    (e : Fin c → ℤ) (j : Fin c) (s_r : Fin (2 ^ m) → ℕ) (A_r : Fin n → Fin (2 ^ m) → ℕ)
    (e_r : Fin n → Fin (2 ^ m) → ℤ) :
    computeHintlessQueryWord n w m Q c B j.val (Cslib.Matrix.toBinary A) sWord (List.ofFn e)
        (List.ofFn s_r) (List.ofFn fun k => List.ofFn (A_r k))
        (List.ofFn fun k => List.ofFn (e_r k)) =
      serializeHintlessQueryFixed
        (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
          A (LWE.decodeSecret n w sWord) (fun k => ((LWE.decodeSecret n w sWord) k).valMinAbs)
          e j (Negacyclic.ofCoeffs fun t => (s_r t : ZMod Q))
          (fun k => Negacyclic.ofCoeffs fun t => (A_r k t : ZMod Q))
          (fun k => Negacyclic.ofCoeffs (e_r k))) := by
  simp only [computeHintlessQueryWord, serializeHintlessQueryFixed, computeSimplePIRQueryWord_eq]
  refine congrArg₂ (· ++ ·) (by
    unfold LWE.serializeSecret
    rw [Cslib.Matrix.toBinary_eq (fun _ : Fin 1 => _), Cslib.Matrix.toBinary_eq]
    simp only [_root_.Matrix.of_apply, hintlessQuery]) ?_
  simp only [computeCenteredRLWECtVecFixed, serializeRLWECtVecFixed, List.flatMap_def,
    List.map_range_eq_ofFn, ← List.ofFn_eq_map]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun k => ?_))
  have hsk : Cslib.Matrix.binaryEntry n w sWord 0 k.val = (LWE.decodeSecret n w sWord k).val := by
    simp only [LWE.decodeSecret, Cslib.Matrix.ofBinary_apply, ZMod.val_natCast]
    exact (Nat.mod_eq_of_lt (Cslib.Matrix.binaryEntry_lt n w sWord 0 k.val)).symm
  have hsInt : (if decide (2 * Cslib.Matrix.binaryEntry n w sWord 0 k.val ≤ 2 ^ w)
      then (Cslib.Matrix.binaryEntry n w sWord 0 k.val : ℤ)
      else (Cslib.Matrix.binaryEntry n w sWord 0 k.val : ℤ) - (2 ^ w : ℤ)) =
      (LWE.decodeSecret n w sWord k).valMinAbs := by
    have : NeZero (2 ^ w) := ⟨(Nat.two_pow_pos w).ne'⟩
    rw [hsk, ZMod.valMinAbs_def_pos]
    have hle : (2 * (LWE.decodeSecret n w sWord k).val ≤ 2 ^ w) ↔
        (LWE.decodeSecret n w sWord k).val ≤ 2 ^ w / 2 := by omega
    simp only [hle, decide_eq_true_eq]
    split_ifs <;> rfl
  congr 1
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, t.isLt, ↓reduceDIte,
      Option.getD_some, hintlessQuery, Negacyclic.coeffs_ofCoeffs, ZMod.val_natCast]
  · refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
    refine congrArg (Cslib.BitString.lowBits Q.size) ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, t.isLt, ↓reduceDIte,
      Option.getD_some, hsInt, hintlessQuery, HintlessPIRParams.rlweScale,
      negacyclicMulBodyEntry, List.map_range_eq_ofFn, List.sum_ofFn, Negacyclic.coeffs_add,
      Pi.add_apply, Negacyclic.coeffs_mul, negacyclicMul, _root_.Matrix.mulVec, dotProduct,
      castPoly, coeffs_mapPoly, Algebra.algebraMap_eq_smul_one, Negacyclic.coeffs_smul,
      Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_one, Int.coe_castRingHom]
    let convZ : ℤ := ∑ u : Fin (2 ^ m),
      if hle : u.val ≤ t.val then
        ((A_r k ⟨t.val - u.val, by omega⟩ : ℕ) : ℤ) * ((s_r u : ℕ) : ℤ)
      else -(((A_r k ⟨2 ^ m + t.val - u.val, by omega⟩ : ℕ) : ℤ) * ((s_r u : ℕ) : ℤ))
    have hconv_eq : (∑ u : Fin (2 ^ m),
        if decide (u.val ≤ t.val) = true then
          (((if h : t.val - u.val < 2 ^ m then some (A_r k ⟨t.val - u.val, h⟩)
              else none).getD 0 : ℕ) : ℤ) *
            (((if h : u.val < 2 ^ m then some (s_r ⟨u.val, h⟩) else none).getD 0 : ℕ) : ℤ)
        else
          -((((if h : 2 ^ m + t.val - u.val < 2 ^ m then some (A_r k ⟨2 ^ m + t.val - u.val, h⟩)
                else none).getD 0 : ℕ) : ℤ) *
            (((if h : u.val < 2 ^ m then some (s_r ⟨u.val, h⟩) else none).getD 0 : ℕ) : ℤ))) =
        convZ := by
      dsimp only [convZ]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hle : u.val ≤ t.val
      · simp [hle, u.isLt, show t.val - u.val < 2 ^ m by omega]
      · simp [hle, u.isLt, show 2 ^ m + t.val - u.val < 2 ^ m by omega]
    rw [hconv_eq]
    have hsum : (convZ : ZMod Q) =
        ∑ u : Fin (2 ^ m), rotMatrix (fun x => (A_r k x : ZMod Q)) t u * (s_r u : ZMod Q) := by
      simp only [convZ, Int.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hle : u.val ≤ t.val
      · simp only [hle, ↓reduceDIte, rotMatrix, _root_.Matrix.of_apply, Int.cast_mul,
          Int.cast_natCast]
      · simp only [hle, ↓reduceDIte, rotMatrix, _root_.Matrix.of_apply, Int.cast_neg, Int.cast_mul,
          Int.cast_natCast, neg_mul]
    have hscale : ((if decide (t.val = 0) then
          ((Q / 2 ^ w : ℕ) : ℤ) * (LWE.decodeSecret n w sWord k).valMinAbs
        else 0 : ℤ) : ZMod Q) =
        ((Q / 2 ^ w : ℕ) : ZMod Q) * ((LWE.decodeSecret n w sWord k).valMinAbs : ZMod Q) *
          (if t.val = 0 then 1 else 0) := by
      by_cases ht0 : t.val = 0
      · simp only [ht0, decide_true, ↓reduceIte, Int.cast_mul, Int.cast_natCast, mul_one]
      · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, mul_zero]
    have hZ : ((((convZ + e_r k t +
        if decide (t.val = 0) then
          ((Q / 2 ^ w : ℕ) : ℤ) * (LWE.decodeSecret n w sWord k).valMinAbs
        else 0) : ℤ) % (Q : ℤ)).toNat : ZMod Q) =
        (∑ u : Fin (2 ^ m), rotMatrix (fun x => (A_r k x : ZMod Q)) t u * (s_r u : ZMod Q) +
          ((Q / 2 ^ w : ℕ) : ZMod Q) * ((LWE.decodeSecret n w sWord k).valMinAbs : ZMod Q) *
            (if t.val = 0 then 1 else 0)) +
          (e_r k t : ZMod Q) := by
      have hnn : 0 ≤ (convZ + e_r k t +
          if decide (t.val = 0) then
            ((Q / 2 ^ w : ℕ) : ℤ) * (LWE.decodeSecret n w sWord k).valMinAbs
          else 0) % (Q : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (NeZero.ne Q))
      rw [← Int.cast_natCast (R := ZMod Q), Int.toNat_of_nonneg hnn, ZMod.intCast_mod,
        Int.cast_add, Int.cast_add, hsum, hscale, add_right_comm]
    have hlt : ((convZ + e_r k t +
        if decide (t.val = 0) then
          ((Q / 2 ^ w : ℕ) : ℤ) * (LWE.decodeSecret n w sWord k).valMinAbs
        else 0) % (Q : ℤ)).toNat < Q := by
      have hpos : (0 : ℤ) < Q := Int.natCast_pos.mpr (NeZero.pos Q)
      exact Int.ofNat_lt.mp (by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
        exact Int.emod_lt_of_pos _ hpos)
    have hval := congrArg ZMod.val hZ
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    exact hval

/-- `negacyclicMulBodyEntry` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_negacyclicMulBodyEntry {α : Type}
    {input : α ↪ List Bool} {d w Q t : α → ℕ}
    {aList sList : α → List ℕ} {erList : α → List ℤ} {sInt : α → ℤ}
    (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (ha : ComputableInPolyTime aList input (encList encNat))
    (hs : ComputableInPolyTime sList input (encList encNat))
    (her : ComputableInPolyTime erList input (encList encIntBin))
    (hsInt : ComputableInPolyTime sInt input encIntBin)
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime
      (fun a => negacyclicMulBodyEntry (d a) (w a) (Q a) (aList a) (sList a) (erList a)
        (sInt a) (t a))
      input encNat := by
  unfold negacyclicMulBodyEntry
  have h1 := ComputableInPolyTime.fst input encUnary
  have hp2 := ComputableInPolyTime.snd input encUnary
  have hbj : ComputableInPolyTime (fun p : α × ℕ => ((sList p.1).getD p.2 0 : ℤ))
      (encProd input encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (by have _ := hs.comp h1; polytime)
  have ha1 : ComputableInPolyTime (fun p : α × ℕ => ((aList p.1).getD (t p.1 - p.2) 0 : ℤ))
      (encProd input encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (by have _ := ha.comp h1; have _ := ht.comp h1; polytime)
  have ha2 : ComputableInPolyTime
      (fun p : α × ℕ => ((aList p.1).getD (d p.1 + t p.1 - p.2) 0 : ℤ))
      (encProd input encUnary) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (by have _ := hd.comp h1; have _ := ha.comp h1; have _ := ht.comp h1; polytime)
  have hmap : ComputableInPolyTime
      (fun p : α × ℕ =>
        let bj : ℤ := ((sList p.1).getD p.2 0 : ℤ)
        if decide (p.2 ≤ t p.1) then ((aList p.1).getD (t p.1 - p.2) 0 : ℤ) * bj
        else -(((aList p.1).getD (d p.1 + t p.1 - p.2) 0 : ℤ) * bj))
      (encProd input encUnary) encIntBin :=
    (ComputableInPolyTime.unary_le' hp2 (ht.comp h1)).ite'
      (ComputableInPolyTime.intBin_mul' ha1 hbj)
      (ComputableInPolyTime.intBin_neg.comp (ComputableInPolyTime.intBin_mul' ha2 hbj))
  have hconv : ComputableInPolyTime
      (fun a => ((List.range (d a)).map fun j =>
        let bj : ℤ := ((sList a).getD j 0 : ℤ)
        if decide (j ≤ t a) then ((aList a).getD (t a - j) 0 : ℤ) * bj
        else -(((aList a).getD (d a + t a - j) 0 : ℤ) * bj)).sum)
      input encIntBin :=
    ComputableInPolyTime.intBin_sum.comp
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hd) hmap)
  have her_t : ComputableInPolyTime (fun a => (erList a).getD (t a) 0) input encIntBin := by
    polytime
  have hdiv : ComputableInPolyTime (fun a => Q a / 2 ^ w a) input encNat :=
    ComputableInPolyTime.binary_div' hQ (ComputableInPolyTime.binary_two_pow.comp hw)
  have hterm : ComputableInPolyTime
      (fun a => if t a == 0 then ((Q a / 2 ^ w a : ℕ) : ℤ) * sInt a else 0)
      input encIntBin :=
    (ComputableInPolyTime.unary_beq ht (ComputableInPolyTime.const 0)).ite'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.intBin_natCast.comp hdiv) hsInt)
      (ComputableInPolyTime.const 0)
  exact (ComputableInPolyTime.intBin_emodNat'
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_add' hconv her_t) hterm)
    hQ).of_enc_eq fun a => congrArg encNat (by
      by_cases h : t a = 0 <;> simp [h])

/-- `computeCenteredRLWECtVecFixed` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_computeCenteredRLWECtVecFixed {α : Type}
    {input : α ↪ List Bool} {n d w Q : α → ℕ} {sWord : α → List Bool}
    {srList : α → List ℕ} {ArList : α → List (List ℕ)} {erList : α → List (List ℤ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (hsr : ComputableInPolyTime srList input (encList encNat))
    (hAr : ComputableInPolyTime ArList input encRLWENatPolyList)
    (her : ComputableInPolyTime erList input encRLWEIntPolyList) :
    ComputableInPolyTime
      (fun a => computeCenteredRLWECtVecFixed (n a) (d a) (w a) (Q a) (sWord a)
        (srList a) (ArList a) (erList a))
      input encBits := by
  unfold computeCenteredRLWECtVecFixed
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp hn) ?_
  have h1 := ComputableInPolyTime.fst input encUnary
  have h11 := h1.comp (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
  have hd1 := hd.comp h1
  have hQsize1 : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => (Q x.1.1).size)
      (encProd (encProd input encUnary) encUnary) encUnary :=
    ComputableInPolyTime.binary_size.comp (hQ.comp h11)
  have hak : ComputableInPolyTime (fun p : α × ℕ => (ArList p.1).getD p.2 [])
      (encProd input encUnary) (encList encNat) := by
    have _ := hAr.comp h1; realize_ppt
  have hek : ComputableInPolyTime (fun p : α × ℕ => (erList p.1).getD p.2 [])
      (encProd input encUnary) (encList encIntBin) := by
    have _ := her.comp h1; realize_ppt
  have hsk : ComputableInPolyTime
      (fun p : α × ℕ => Cslib.Matrix.binaryEntry (n p.1) (w p.1) (sWord p.1) 0 p.2)
      (encProd input encUnary) encNat := by
    have _ := hn.comp h1
    have _ := hw.comp h1
    have _ := hsWord.comp h1
    polytime
  have hsInt : ComputableInPolyTime
      (fun p : α × ℕ =>
        let sk := Cslib.Matrix.binaryEntry (n p.1) (w p.1) (sWord p.1) 0 p.2
        if decide (2 * sk ≤ 2 ^ w p.1) then (sk : ℤ) else (sk : ℤ) - (2 ^ w p.1 : ℤ))
      (encProd input encUnary) encIntBin := by
    have _ := hw.comp h1; polytime
  have hmask : ComputableInPolyTime
      (fun p : α × ℕ => (List.range (d p.1)).flatMap fun t =>
        Cslib.BitString.lowBits (Q p.1).size (((ArList p.1).getD p.2 []).getD t 0 % Q p.1))
      (encProd input encUnary) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp hd1)
      (ComputableInPolyTime.bitsLow hQsize1 (ComputableInPolyTime.binary_mod'
        (by
          have _ := hak.comp (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
          polytime)
        (hQ.comp h11)))
  have hbody : ComputableInPolyTime
      (fun p : α × ℕ => (List.range (d p.1)).flatMap fun t =>
        Cslib.BitString.lowBits (Q p.1).size
          (negacyclicMulBodyEntry (d p.1) (w p.1) (Q p.1) ((ArList p.1).getD p.2 [])
            (srList p.1) ((erList p.1).getD p.2 [])
            (let sk := Cslib.Matrix.binaryEntry (n p.1) (w p.1) (sWord p.1) 0 p.2
             if decide (2 * sk ≤ 2 ^ w p.1) then (sk : ℤ) else (sk : ℤ) - (2 ^ w p.1 : ℤ)) t))
      (encProd input encUnary) encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp hd1) (ComputableInPolyTime.bitsLow hQsize1 ?_)
    have _ := hd1.comp (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
    have _ := hw.comp h11
    have _ := hQ.comp h11
    have _ := hak.comp (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
    have _ := hsr.comp h11
    have _ := hek.comp (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
    have _ := hsInt.comp (ComputableInPolyTime.fst (encProd input encUnary) encUnary)
    realize_ppt
  exact ComputableInPolyTime.bitsAppend hmask hbody

/-- `computeHintlessQueryWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_computeHintlessQueryWord {α : Type}
    {input : α ↪ List Bool} {n w m Q j : α → ℕ} {crsWord sWord : α → List Bool}
    {eList : α → List ℤ} {srList : α → List ℕ}
    {ArList : α → List (List ℕ)} {erList : α → List (List ℤ)} (c B : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hd : ComputableInPolyTime (fun a => 2 ^ m a) input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hj : ComputableInPolyTime j input encUnary)
    (hcrs : ComputableInPolyTime crsWord input encBits)
    (hsWord : ComputableInPolyTime sWord input encBits)
    (he : ComputableInPolyTime eList input (encList encIntBin))
    (hsr : ComputableInPolyTime srList input (encList encNat))
    (hAr : ComputableInPolyTime ArList input encRLWENatPolyList)
    (her : ComputableInPolyTime erList input encRLWEIntPolyList) :
    ComputableInPolyTime
      (fun a => computeHintlessQueryWord (n a) (w a) (m a) (Q a) c B (j a)
        (crsWord a) (sWord a) (eList a) (srList a) (ArList a) (erList a))
      input encBits :=
  ComputableInPolyTime.bitsAppend
    (computableInPolyTime_computeSimplePIRQueryWord c B hn hw hj hcrs hsWord he)
    (computableInPolyTime_computeCenteredRLWECtVecFixed hn hd hw hQ hsWord hsr hAr her)

/-- PPT sampler for the approximate RLWE secret, mask, and error lists `(srList, ArList, erList)`.
-/
@[expose] noncomputable def sampleHintlessRLWEParts (n d Q η_rlwe prec : ℕ) :
    ProbComp (List ℕ × List (List ℕ) × List (List ℤ)) := do
  let polyMod := OracleComp.replicate d (ProbComp.sampleModNat (Q.size + prec) Q)
  let srList ← polyMod
  let ArList ← OracleComp.replicate n polyMod
  let erList ← OracleComp.replicate n
    (OracleComp.replicate d (ProbComp.sampleCenteredBinomial η_rlwe))
  return (srList, ArList, erList)

/-- Uniform strict-PPT realizability of `sampleHintlessRLWEParts`. -/
theorem isPPTOn_sampleHintlessRLWEParts {α : Type} {input : α ↪ List Bool}
    {n d Q η_rlwe prec : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hQ : ComputableInPolyTime Q input encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe input encUnary)
    (hprec : ComputableInPolyTime prec input encUnary) :
    IsPPTOn input
      (encProd (encList encNat) (encProd encRLWENatPolyList encRLWEIntPolyList))
      (fun a => sampleHintlessRLWEParts (n a) (d a) (Q a) (η_rlwe a) (prec a)) := by
  have hmod : IsPPTOn input encNat (fun a => ProbComp.sampleModNat ((Q a).size + prec a) (Q a)) :=
    isPPTOn_sampleModNat (by have _ := ComputableInPolyTime.binary_size.comp hQ; realize_ppt) hQ
  have hcb : IsPPTOn input encIntBin (fun a => ProbComp.sampleCenteredBinomial (η_rlwe a)) :=
    ComputableInPolyTime.sampleCenteredBinomial hη_rlwe
  realize_ppt [sampleHintlessRLWEParts]

/-- Uniform strict-PPT word-level query sampler for `hintlessApproxQueryWordLaw`. -/
@[expose] noncomputable def hintlessQueryWordSamp (n w η m Q η_rlwe : ℕ → ℕ)
    (r c B : ℕ) (κ : ℕ) (crsWord : List Bool) (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let sWord ← BitString.sampleList (n κ * w κ)
  let eList ← OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η κ))
  let (s_rList, A_rList, e_rList) ←
    sampleHintlessRLWEParts (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ) κ
  return computeHintlessQueryWord (n κ) (w κ) (m κ) (Q κ) c B idx.2.val crsWord sWord eList
    s_rList A_rList e_rList

/-- Approximate per-query wire distribution replacing exact uniform `ZMod (Q κ)` sampling in
`hintlessQueryWordLaw` with `ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)`. -/
@[expose] noncomputable def hintlessApproxQueryWordLaw {r : ℕ} (n w η m Q η_rlwe : ℕ)
    (c B prec : ℕ) (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w)))
    (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let s ← LWE.sampleVector n w
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  let s_r ← OracleComp.replicateFin (2 ^ m)
    ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q)
  let A_r ← OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
    ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q))
  let e_r ← OracleComp.replicateFin n
    (OracleComp.replicateFin (2 ^ m) (ProbComp.sampleCenteredBinomial η_rlwe))
  let P : HintlessPIRParams := { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q }
  let q := hintlessQuery P A s (fun k => (s k).valMinAbs) e idx.2
    (Negacyclic.ofCoeffs s_r) (fun k => Negacyclic.ofCoeffs (A_r k))
    (fun k => Negacyclic.ofCoeffs (e_r k))
  return serializeHintlessQueryFixed q

/-- `hintlessQueryWordSamp` has the exact law of `hintlessApproxQueryWordLaw`. -/
theorem eval_hintlessQueryWordSamp_eq {n w η m Q η_rlwe : ℕ → ℕ} [∀ κ, NeZero (Q κ)]
    {r c B κ : ℕ} (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (idx : Fin r × Fin c) :
    ProbComp.eval (hintlessQueryWordSamp n w η m Q η_rlwe r c B κ (Cslib.Matrix.toBinary A) idx) =
      ProbComp.eval (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ)
        c B κ A idx) := by
  have hsr_law : ProbComp.eval (OracleComp.replicateFin (2 ^ m κ)
      ((Nat.cast : ℕ → ZMod (Q κ)) <$> ProbComp.sampleModNat ((Q κ).size + κ) (Q κ))) =
    (ProbComp.eval (OracleComp.replicateFin (2 ^ m κ)
      (ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)))).map
      (fun v t => (v t : ZMod (Q κ))) :=
    ProbComp.eval_replicateFin_map_coords (2 ^ m κ) _ Nat.cast
  have hAr_law : ProbComp.eval (OracleComp.replicateFin (n κ) (OracleComp.replicateFin (2 ^ m κ)
      ((Nat.cast : ℕ → ZMod (Q κ)) <$> ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)))) =
    (ProbComp.eval (OracleComp.replicateFin (n κ) (OracleComp.replicateFin (2 ^ m κ)
      (ProbComp.sampleModNat ((Q κ).size + κ) (Q κ))))).map
      (fun M k t => (M k t : ZMod (Q κ))) := by
    rw [ProbComp.eval_replicateFin, hsr_law, ← ProbComp.eval_map, ← ProbComp.eval_replicateFin,
      ProbComp.eval_replicateFin_map_coords]
  have hAr_ofFn : ProbComp.eval (OracleComp.replicateFin (n κ)
      (List.ofFn <$> OracleComp.replicateFin (2 ^ m κ)
        (ProbComp.sampleModNat ((Q κ).size + κ) (Q κ)))) =
    (ProbComp.eval (OracleComp.replicateFin (n κ) (OracleComp.replicateFin (2 ^ m κ)
      (ProbComp.sampleModNat ((Q κ).size + κ) (Q κ))))).map (fun M k => List.ofFn (M k)) :=
    ProbComp.eval_replicateFin_map_coords (n κ) _ List.ofFn
  have her_ofFn : ProbComp.eval (OracleComp.replicateFin (n κ)
      (List.ofFn <$> OracleComp.replicateFin (2 ^ m κ)
        (ProbComp.sampleCenteredBinomial (η_rlwe κ)))) =
    (ProbComp.eval (OracleComp.replicateFin (n κ) (OracleComp.replicateFin (2 ^ m κ)
      (ProbComp.sampleCenteredBinomial (η_rlwe κ))))).map (fun M k => List.ofFn (M k)) :=
    ProbComp.eval_replicateFin_map_coords (n κ) _ List.ofFn
  simp only [hintlessQueryWordSamp, hintlessApproxQueryWordLaw, sampleHintlessRLWEParts,
    BitString.eval_sampleList, ← OracleComp.map_ofFn_replicateFin, LWE.eval_sampleVector,
    ← map_ofRowWord_uniformList (n κ) (w κ), hsr_law, hAr_law, hAr_ofFn, her_ofFn, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun sWord => ?_)
  refine congrArg (PMF.bind _) (funext fun e => ?_)
  refine congrArg (PMF.bind _) (funext fun s_r => ?_)
  refine congrArg (PMF.bind _) (funext fun A_r => ?_)
  refine congrArg (PMF.bind _) (funext fun e_r => ?_)
  exact congrArg PMF.pure (computeHintlessQueryWord_eq A sWord e idx.2 s_r A_r e_r)

/-- `hintlessQueryWordSamp` is uniform strict-PPT. -/
theorem isPPT_hintlessQueryWordSamp {n w η m Q η_rlwe : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => hintlessQueryWordSamp n w η m Q η_rlwe r c B p.1 p.2.1 p.2.2) := by
  let encP := encProd encUnary (encProd encBits encIdx)
  have hcol : ComputableInPolyTime (fun p : ℕ × List Bool × (Fin r × Fin c) => p.2.2.2.val)
      encP encUnary :=
    ComputableInPolyTime.finite_cases (tag := fun p : ℕ × List Bool × (Fin r × Fin c) => p.2.2)
      (tagEncoding := encIdx) (branch := fun idx _ => idx.2.val) (by realize_ppt)
      fun _ => ComputableInPolyTime.const _
  let h1 := ComputableInPolyTime.fst encUnary (encProd encBits encIdx)
  have hs : IsPPTOn encP encBits (fun p => BitString.sampleList (n p.1 * w p.1)) :=
    ComputableInPolyTime.sampleList (by
      have _ := hn.comp h1; have _ := hw.comp h1
      realize_ppt)
  have he : IsPPTOn (encProd encP encBits) (encList encIntBin)
      (fun x => OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η x.1.1))) :=
    (ComputableInPolyTime.sampleCenteredBinomial
      (hη.comp (h1.comp (ComputableInPolyTime.fst encP encBits)))).replicate
      (ComputableInPolyTime.const c)
  have h111 := h1.comp ((ComputableInPolyTime.fst encP encBits).comp
    (ComputableInPolyTime.fst (encProd encP encBits) (encList encIntBin)))
  have hrlwe := isPPTOn_sampleHintlessRLWEParts
    (n := fun x : ((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ => n x.1.1.1)
    (d := fun x => 2 ^ m x.1.1.1) (Q := fun x => Q x.1.1.1) (η_rlwe := fun x => η_rlwe x.1.1.1)
    (prec := fun x => x.1.1.1)
    (hn.comp h111) (hd.comp h111) (hQ.comp h111) (hη_rlwe.comp h111) h111
  let encX := encProd (encProd encP encBits) (encList encIntBin)
  let encRlwe := encProd (encList encNat) (encProd encRLWENatPolyList encRLWEIntPolyList)
  let encY := encProd encX encRlwe
  have hy3 : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.1.1.1)
      encY (encProd encUnary (encProd encBits encIdx)) :=
    (ComputableInPolyTime.fst encP encBits).comp
      ((ComputableInPolyTime.fst (encProd encP encBits) (encList encIntBin)).comp
        (ComputableInPolyTime.fst encX encRlwe))
  have hyκ : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.1.1.1.1)
      encY encUnary := h1.comp hy3
  have hyCrs : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.1.1.1.2.1)
      encY encBits :=
    (ComputableInPolyTime.fst encBits encIdx).comp
      ((ComputableInPolyTime.snd encUnary (encProd encBits encIdx)).comp hy3)
  have hyS : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.1.1.2)
      encY encBits :=
    (ComputableInPolyTime.snd encP encBits).comp
      ((ComputableInPolyTime.fst (encProd encP encBits) (encList encIntBin)).comp
        (ComputableInPolyTime.fst encX encRlwe))
  have hyE : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.1.2)
      encY (encList encIntBin) :=
    (ComputableInPolyTime.snd (encProd encP encBits) (encList encIntBin)).comp
      (ComputableInPolyTime.fst encX encRlwe)
  have hyR := ComputableInPolyTime.snd encX encRlwe
  have hySr : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.2.1)
      encY (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat)
      (encProd (encList (encList encNat)) (encList (encList encIntBin)))).comp hyR
  have hyR2 := (ComputableInPolyTime.snd (encList encNat)
    (encProd (encList (encList encNat)) (encList (encList encIntBin)))).comp hyR
  have hyAr : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.2.2.1)
      encY (encList (encList encNat)) :=
    (ComputableInPolyTime.fst (encList (encList encNat)) (encList (encList encIntBin))).comp hyR2
  have hyEr : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) => y.2.2.2)
      encY (encList (encList encIntBin)) :=
    (ComputableInPolyTime.snd (encList (encList encNat)) (encList (encList encIntBin))).comp hyR2
  have hcomp : ComputableInPolyTime
      (fun y : (((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ) ×
          (List ℕ × List (List ℕ) × List (List ℤ)) =>
        computeHintlessQueryWord (n y.1.1.1.1) (w y.1.1.1.1) (m y.1.1.1.1) (Q y.1.1.1.1) c B
          y.1.1.1.2.2.2.val y.1.1.1.2.1 y.1.1.2 y.1.2 y.2.1 y.2.2.1 y.2.2.2)
      encY encBits :=
    computableInPolyTime_computeHintlessQueryWord c B
      (hn.comp hyκ) (hw.comp hyκ) (hd.comp hyκ) (hQ.comp hyκ) (hcol.comp hy3)
      hyCrs hyS hyE hySr hyAr hyEr
  simpa only [hintlessQueryWordSamp, bind_pure_comp] using
    hs.bind_with (he.bind_with (hrlwe.map_with hcomp))

private theorem closeTo_hintlessQueryWordLaw_approx {r : ℕ} (n w η m Q η_rlwe c B prec : ℕ)
    [NeZero Q] (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    CloseTo
      (ProbComp.eval (hintlessQueryWordLaw n w η m Q η_rlwe c B A idx))
      (ProbComp.eval (hintlessApproxQueryWordLaw n w η m Q η_rlwe c B prec A idx))
      ((((1 + n) * 2 ^ m : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ prec : ℝ≥0) := by
  let coeffLaw : PMF (ZMod Q) :=
    (ProbComp.eval (ProbComp.sampleModNat (Q.size + prec) Q)).map (Nat.cast : ℕ → ZMod Q)
  have hcoeff := closeTo_uniform_sampleModNat_residue Q prec
  have hsr : CloseTo
      (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q))
      ((ProbComp.eval (OracleComp.replicateFin (2 ^ m)
        ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q))).map
        (fun v _ => v))
      (((2 ^ m : ℕ) : ℝ≥0∞) / 2 ^ prec) := by
    have hs := (hcoeff.iid (2 ^ m)).map (fun (v : Fin (2 ^ m) → ZMod Q) (_ : Fin 1) => v)
    rw [show (fun (v : Fin (2 ^ m) → ZMod Q) (_ : Fin 1) => v) =
      ⇑(Equiv.funUnique (Fin 1) (Fin (2 ^ m) → ZMod Q)).symm from rfl,
      PMF.iid_eq_pi, PMF.pi_uniformOfFintype,
      PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) (Fin (2 ^ m) → ZMod Q)).symm] at hs
    change CloseTo (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m) → ZMod Q))
      ((PMF.iid coeffLaw (2 ^ m)).map fun v _ => v) _ at hs
    simpa only [PMF.iid_eq_pi, ProbComp.eval_replicateFin, ProbComp.eval_map, coeffLaw,
      mul_one_div] using hs
  let eM : (Fin n → Fin (2 ^ m) → ZMod Q) ≃
      _root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q) :=
    { toFun := fun M k _ => M k
      invFun := fun M k => M k 0
      left_inv := fun _ => rfl
      right_inv := fun M => by ext k j; rw [Fin.eq_zero j] }
  have hAr : CloseTo
      (PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q)))
      ((ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
        ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q)))).map eM)
      (((n * 2 ^ m : ℕ) : ℝ≥0∞) / 2 ^ prec) := by
    have hA := ((hcoeff.iid (2 ^ m)).iid n).map eM
    simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, PMF.uniformOfFintype_map_equiv] at hA
    have hpi : (PMF.pi fun _ : Fin n => PMF.pi fun _ : Fin (2 ^ m) => coeffLaw) =
        ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
          ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q))) := by
      simp only [ProbComp.eval_replicateFin, ProbComp.eval_map, coeffLaw]
    rw [hpi] at hA
    refine hA.mono ?_
    rw [mul_one_div, ← mul_div_assoc, ← Nat.cast_mul]
  simp only [hintlessQueryWordLaw, hintlessApproxQueryWordLaw, pmf_norm, ProbComp.eval_uniform]
  refine CloseTo.bind_right _ fun s _ => CloseTo.bind_right _ fun e _ => ?_
  have hinner (v : Fin (2 ^ m) → ZMod Q) :
      CloseTo
        ((PMF.uniformOfFintype (_root_.Matrix (Fin n) (Fin 1) (Fin (2 ^ m) → ZMod Q))).bind
          fun a_1 => (ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
            (ProbComp.sampleCenteredBinomial η_rlwe)))).bind fun a_2 =>
            PMF.pure (serializeHintlessQueryFixed
              (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q } A s
                (fun k => (s k).valMinAbs) e idx.2 { coeffs := v }
                (fun k => { coeffs := a_1 k 0 }) fun k => { coeffs := a_2 k })))
        ((ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
          ((Nat.cast : ℕ → ZMod Q) <$> ProbComp.sampleModNat (Q.size + prec) Q)))).bind
          fun a_1 => (ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
            (ProbComp.sampleCenteredBinomial η_rlwe)))).bind fun a_2 =>
            PMF.pure (serializeHintlessQueryFixed
              (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q } A s
                (fun k => (s k).valMinAbs) e idx.2 { coeffs := v }
                (fun k => { coeffs := a_1 k }) fun k => { coeffs := a_2 k })))
        (((n * 2 ^ m : ℕ) : ℝ≥0∞) / 2 ^ prec) := by
    have h1 := hAr.bind fun a_1 _ => CloseTo.refl
      ((ProbComp.eval (OracleComp.replicateFin n (OracleComp.replicateFin (2 ^ m)
        (ProbComp.sampleCenteredBinomial η_rlwe)))).bind fun a_2 =>
        PMF.pure (serializeHintlessQueryFixed
          (hintlessQuery { r := r, c := c, n := n, B := B, w := w, m := m, Q := Q } A s
            (fun k => (s k).valMinAbs) e idx.2 { coeffs := v }
            (fun k => { coeffs := a_1 k 0 }) fun k => { coeffs := a_2 k })))
    rw [PMF.bind_map, add_zero] at h1
    exact h1
  have hstep := hsr.bind fun a _ => hinner (a 0)
  rw [PMF.bind_map] at hstep
  simp only [Function.comp_def] at hstep
  refine hstep.mono ?_
  simp only [← ENNReal.add_div, ← Nat.cast_add]
  rw [show (2 ^ m + n * 2 ^ m : ℕ) = (1 + n) * 2 ^ m by ring]
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  exact le_rfl

private theorem closeTo_runStatelessSuffix_approx {ι β : Type} {P : OfflineOnlineCPIR ι β}
    {κ numQueries : ℕ} (crs : P.CRS κ) (setupWire hintWire : List Bool)
    (strat : AdaptiveQueryStrategy P κ numQueries)
    (qLaw₁ qLaw₂ : ι → ProbComp (List Bool)) {δ : ℝ≥0}
    (hq : ∀ i, CloseTo (ProbComp.eval (qLaw₁ i)) (ProbComp.eval (qLaw₂ i)) δ)
    (m rem : ℕ) (hle : m + rem ≤ numQueries) (hist : Fin m → List Bool) :
    CloseTo
      (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix crs setupWire hintWire strat qLaw₁
        m rem hle hist))
      (ProbComp.eval (OfflineOnlineCPIR.runStatelessSuffix crs setupWire hintWire strat qLaw₂
        m rem hle hist))
      (((rem : ℝ≥0) * δ : ℝ≥0) : ℝ≥0∞) := by
  induction rem with
  | zero => simp [OfflineOnlineCPIR.runStatelessSuffix, CloseTo.refl]
  | succ rem ih =>
    simp only [OfflineOnlineCPIR.runStatelessSuffix, pmf_norm]
    refine ((ih (by omega)).bind fun qs _ =>
      (hq (strat.choose ⟨m + rem, hle⟩ crs setupWire hintWire qs)).map _).mono ?_
    push_cast [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact le_rfl

/-- Word-level Module-LWE distinguisher simulating `hintlessStepMLWEDist` with
`hintlessApproxSimQueryWord` and `hintlessApproxQueryWordLaw`. -/
@[expose] noncomputable def hintlessStepMLWEWordDistinguisher
    (n w η m Q η_rlwe : ℕ → ℕ) (r c B numQueries : ℕ)
    (fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher) : Crypto.Distinguisher :=
  fun κ sw => do
    let keys ← LWE.keyGenSerialized (n κ) c (w κ) (η κ)
    let crsWord := extractSimplePIRCRSWord c (n κ) (w κ) keys.1
    let hist ← OracleComp.replicate t.val
      (hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ)
    let idx_t := fs t (κ, crsWord, [], [], hist)
    let qVecWord := extractSimplePIRQueryWord c (n κ) (w κ) B idx_t.2.val keys.1
    let ctSWord := extractCenteredRLWECtVecFixed (n κ) (2 ^ m κ) (w κ) (Q κ) keys.2 sw
    let q_t := qVecWord ++ ctSWord
    let tailFs := List.ofFn fun u : Fin (numQueries - (t.val + 1)) =>
      fs ⟨t.val + 1 + u.val, by omega⟩
    let qs ← OfflineOnlineCPIR.runStatelessSuffixList
      (hintlessQueryWordSamp n w η m Q η_rlwe r c B)
      tailFs κ crsWord [] [] (hist ++ [q_t])
    Adv κ (OfflineOnlineCPIR.encServerViewWords (crsWord, [], [], qs))

/-- `hintlessStepMLWEWordDistinguisher` is uniform strict-PPT. -/
theorem isPPT_hintlessStepMLWEWordDistinguisher {n w η m Q η_rlwe : ℕ → ℕ}
    {r c B numQueries : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary)
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin numQueries) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv) :
    IsPPT encBool
      (hintlessStepMLWEWordDistinguisher n w η m Q η_rlwe r c B numQueries fs t Adv) := by
  let encP := encProd encUnary encBits
  let encKeys := encProd encBits encBits
  let encX := encProd encP encKeys
  let encY := encProd encX (encList encBits)
  let encZ := encProd encY (encList encBits)
  have hkeys : IsPPTOn encP encKeys
      (fun p => LWE.keyGenSerialized (n p.1) c (w p.1) (η p.1)) :=
    LWE.isPPTOn_keyGenSerialized (hn.comp (.fst _ _)) (.const c) (hw.comp (.fst _ _))
      (hη.comp (.fst _ _))
  have hhist : IsPPTOn encX (encList encBits)
      (fun p => OracleComp.replicate t.val
        (hintlessSimQueryWordSamp (n p.1.1) (w p.1.1) (m p.1.1) (Q p.1.1) c p.1.1)) :=
    ((isPPT_hintlessSimQueryWordSamp c hn hw hd hQ).preprocess
      ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst encP encKeys))).replicate
      (.const t.val)
  have htail := OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := hintlessQueryWordSamp n w η m Q η_rlwe r c B)
    (isPPT_hintlessQueryWordSamp encIdx hn hw hη hd hQ hη_rlwe)
    (List.ofFn fun u : Fin (numQueries - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩)
    fun f hf => by obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hf; exact hfs _
  have hκY : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool) => x.1.1.1)
      encY encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      ((ComputableInPolyTime.fst encP encKeys).comp
        (ComputableInPolyTime.fst encX (encList encBits)))
  have hkeys1Y : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool) => x.1.2.1)
      encY encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encP encKeys).comp
        (ComputableInPolyTime.fst encX (encList encBits)))
  have hkeys2Y : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool) => x.1.2.2)
      encY encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encP encKeys).comp
        (ComputableInPolyTime.fst encX (encList encBits)))
  have hswY : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool) => x.1.1.2)
      encY encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      ((ComputableInPolyTime.fst encP encKeys).comp
        (ComputableInPolyTime.fst encX (encList encBits)))
  have hhistY : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool) => x.2)
      encY (encList encBits) :=
    ComputableInPolyTime.snd encX (encList encBits)
  have hft : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool) =>
        fs t (x.1.1.1, extractSimplePIRCRSWord c (n x.1.1.1) (w x.1.1.1) x.1.2.1, [], [], x.2))
      encY encIdx := by
    refine (hfs t).comp ?_
    unfold OfflineOnlineCPIR.encAdaptiveInput
    have _ := hn.comp hκY
    have _ := hw.comp hκY
    have _ := hkeys1Y
    have _ := hhistY
    realize_ppt
  have hidx := ComputableInPolyTime.finite_cases (output := encUnary) (tag := _)
    (tagEncoding := encIdx) (branch := fun idx _ => idx.2.val) hft fun _ => .const _
  have hprep : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool) =>
        (x.1.1.1, extractSimplePIRCRSWord c (n x.1.1.1) (w x.1.1.1) x.1.2.1, [], [],
          x.2 ++ [extractSimplePIRQueryWord c (n x.1.1.1) (w x.1.1.1) B
              (fs t (x.1.1.1, extractSimplePIRCRSWord c (n x.1.1.1) (w x.1.1.1) x.1.2.1,
                [], [], x.2)).2.val x.1.2.1 ++
            extractCenteredRLWECtVecFixed (n x.1.1.1) (2 ^ m x.1.1.1) (w x.1.1.1) (Q x.1.1.1)
              x.1.2.2 x.1.1.2]))
      encY OfflineOnlineCPIR.encAdaptiveInput := by
    unfold OfflineOnlineCPIR.encAdaptiveInput
    have _ := hn.comp hκY
    have _ := hw.comp hκY
    have _ := hd.comp hκY
    have _ := hQ.comp hκY
    have _ := hkeys1Y
    have _ := hkeys2Y
    have _ := hswY
    have _ := hhistY
    have _ := hidx
    realize_ppt
  have hκZ : ComputableInPolyTime
      (fun y : (((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool)) ×
          List (List Bool) => y.1.1.1.1)
      encZ encUnary :=
    hκY.comp (ComputableInPolyTime.fst encY (encList encBits))
  have hadvPrep : ComputableInPolyTime
      (fun y : (((ℕ × List Bool) × (List Bool × List Bool)) × List (List Bool)) ×
          List (List Bool) =>
        (y.1.1.1.1, OfflineOnlineCPIR.encServerViewWords
          (extractSimplePIRCRSWord c (n y.1.1.1.1) (w y.1.1.1.1) y.1.1.2.1, [], [], y.2)))
      encZ encP := by
    unfold OfflineOnlineCPIR.encServerViewWords
    have _ := hn.comp hκZ
    have _ := hw.comp hκZ
    have _ := hkeys1Y.comp (ComputableInPolyTime.fst encY (encList encBits))
    have _ := ComputableInPolyTime.snd encY (encList encBits)
    realize_ppt
  exact hkeys.bind_with (hhist.bind_with ((htail.preprocess hprep).bind_with
    (hAdv.on.preprocess hadvPrep)))

/-- Distributional equality between `hintlessStepMLWEWordDistinguisher` on
`ModuleLWE.encodeSample (A_r, b_r)` and `hintlessStepMLWEDist` with approximate simulator/tail. -/
theorem eval_hintlessStepMLWEWordDistinguisher_eq {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B numQueries κ : ℕ}
    {strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries}
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (setupWire hintWire : List Bool) (hist : Fin k.val → List Bool),
      fs k (κ, Cslib.Matrix.toBinary A, setupWire, hintWire, List.ofFn hist) =
        strat.choose k A setupWire hintWire hist)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher)
    (A_r : _root_.Matrix (Fin (n κ)) (Fin 1) (Fin (2 ^ m κ) → ZMod (Q κ)))
    (b_r : Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) :
    ProbComp.eval (hintlessStepMLWEWordDistinguisher n w η m Q η_rlwe r c B numQueries fs t Adv κ
        (ModuleLWE.encodeSample (A_r, b_r))) =
      ProbComp.eval (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
        (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v))
        t A_r b_r) := by
  have hQeq : t.val + 1 + (numQueries - (t.val + 1)) = numQueries := by omega
  have hrep : ProbComp.eval (OracleComp.replicate t.val
      (hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ)) =
      (ProbComp.eval (OfflineOnlineCPIR.runIdealLoop
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) t.val)).map List.ofFn := by
    rw [OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop]
    congr 1
    induction t.val with
    | zero => simp [OfflineOnlineCPIR.runIdealLoop]
    | succ k ih =>
      simp only [OfflineOnlineCPIR.runIdealLoop, pmf_norm, ih, eval_hintlessSimQueryWordSamp_eq]
  simp only [hintlessStepMLWEWordDistinguisher, hintlessStepMLWEDist, LWE.eval_keyGenSerialized,
    LWE.keyGen, LWE.eval_sampleKeyInputs, LWE.serializePublicMatrix, LWE.publicMatrixInt,
    LWE.publicMatrix_eq_augmentedMatrix, extractSimplePIRCRSWord_eq, LWE.eval_sampleMatrix,
    LWE.eval_sampleVector, hrep, pmf_norm]
  pmf_swap
  rename_i A hist s e
  have hsnoc : List.ofFn hist ++
      [extractSimplePIRQueryWord c (n κ) (w κ) B
          (fs t (κ, Cslib.Matrix.toBinary A, [], [], List.ofFn hist)).2.val
          (Cslib.Matrix.toBinary (LWE.augmentedMatrix A
            (A *ᵥ s + fun k => (e k : ZMod (2 ^ w κ))))) ++
        extractCenteredRLWECtVecFixed (n κ) (2 ^ m κ) (w κ) (Q κ) (LWE.serializeSecret s)
          (ModuleLWE.encodeSample (A_r, b_r))] =
      List.ofFn (Fin.snoc hist (serializeHintlessQueryFixed
        (P := { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ })
        ⟨simplePIROnlineQuery B A s e (strat.choose t A [] [] hist).2,
          moduleLWEPairToRLWECtVecOf (w κ) (fun k => (s k).valMinAbs) (A_r, b_r)⟩)) := by
    rw [hfs t A [] [] hist, extractSimplePIRQueryWord_eq,
      extractCenteredRLWECtVecFixed_encodeSample (Nat.two_pow_pos (m κ)).ne',
      List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, serializeHintlessQueryFixed, simplePIROnlineQuery]
    refine congrArg₂ (· ++ ·) rfl (congrArg (fun x => [x]) (congrArg₂ (· ++ ·) (by
      unfold LWE.serializeSecret
      rw [Cslib.Matrix.toBinary_eq (fun _ : Fin 1 => _), Cslib.Matrix.toBinary_eq]
      simp only [_root_.Matrix.of_apply]) rfl))
  rw [hsnoc, OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) (crs := A)
    (crsWord := Cslib.Matrix.toBinary A) (hintWire := [])
    (fun i => eval_hintlessQueryWordSamp_eq A i) (fun k h => hfs k A [] [] h)
    (t.val + 1) (numQueries - (t.val + 1)) hQeq.le _]
  simp only [pmf_norm, OfflineOnlineCPIR.encodeMultiQueryServerView, Cslib.Matrix.encBinary]
  refine congrArg (ProbComp.eval _).bind (funext fun qs => ?_)
  rw [OfflineOnlineCPIR.ofFn_cast_eq hQeq qs]
  rfl

/-- Word-level LWE distinguisher simulating `hintlessStepLWEDist` with `hintlessApproxSimQueryWord`,
`sampleApproxRLWECtVecFixed`, and `hintlessApproxQueryWordLaw`. -/
@[expose] noncomputable def hintlessStepLWEWordDistinguisher
    (n w η m Q η_rlwe : ℕ → ℕ) (r c B numQueries : ℕ)
    (fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher) : Crypto.Distinguisher :=
  fun κ matWord => do
    let crsWord := extractSimplePIRCRSWord c (n κ) (w κ) matWord
    let hist ← OracleComp.replicate t.val
      (hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ)
    let idx_t := fs t (κ, crsWord, [], [], hist)
    let qVecWord := extractSimplePIRQueryWord c (n κ) (w κ) B idx_t.2.val matWord
    let ctSWord ← sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ
    let q_t := qVecWord ++ ctSWord
    let tailFs := List.ofFn fun u : Fin (numQueries - (t.val + 1)) =>
      fs ⟨t.val + 1 + u.val, by omega⟩
    let qs ← OfflineOnlineCPIR.runStatelessSuffixList
      (hintlessQueryWordSamp n w η m Q η_rlwe r c B)
      tailFs κ crsWord [] [] (hist ++ [q_t])
    Adv κ (OfflineOnlineCPIR.encServerViewWords (crsWord, [], [], qs))

/-- `hintlessStepLWEWordDistinguisher` is uniform strict-PPT. -/
theorem isPPT_hintlessStepLWEWordDistinguisher {n w η m Q η_rlwe : ℕ → ℕ}
    {r c B numQueries : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary)
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin numQueries) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv) :
    IsPPT encBool
      (hintlessStepLWEWordDistinguisher n w η m Q η_rlwe r c B numQueries fs t Adv) := by
  let encP := encProd encUnary encBits
  let encX := encProd encP (encList encBits)
  let encY := encProd encX encBits
  let encZ := encProd encY (encList encBits)
  have hhist : IsPPTOn encP (encList encBits)
      (fun p => OracleComp.replicate t.val
        (hintlessSimQueryWordSamp (n p.1) (w p.1) (m p.1) (Q p.1) c p.1)) :=
    ((isPPT_hintlessSimQueryWordSamp c hn hw hd hQ).preprocess (.fst _ _)).replicate
      (.const t.val)
  have hκX : ComputableInPolyTime (fun x : (ℕ × List Bool) × List (List Bool) => x.1.1)
      encX encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst encP (encList encBits))
  have hmatX : ComputableInPolyTime (fun x : (ℕ × List Bool) × List (List Bool) => x.1.2)
      encX encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst encP (encList encBits))
  have hhistX : ComputableInPolyTime (fun x : (ℕ × List Bool) × List (List Bool) => x.2)
      encX (encList encBits) :=
    ComputableInPolyTime.snd encP (encList encBits)
  have hct : IsPPTOn encX encBits
      (fun x => sampleApproxRLWECtVecFixed (n x.1.1) (2 ^ m x.1.1) (Q x.1.1) x.1.1) :=
    (isPPTOn_sampleApproxRLWECtVecFixed hn hd hQ).preprocess hκX
  have htail := OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := hintlessQueryWordSamp n w η m Q η_rlwe r c B)
    (isPPT_hintlessQueryWordSamp encIdx hn hw hη hd hQ hη_rlwe)
    (List.ofFn fun u : Fin (numQueries - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩)
    fun f hf => by obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hf; exact hfs _
  have hft : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List (List Bool) =>
        fs t (x.1.1, extractSimplePIRCRSWord c (n x.1.1) (w x.1.1) x.1.2, [], [], x.2))
      encX encIdx := by
    refine (hfs t).comp ?_
    unfold OfflineOnlineCPIR.encAdaptiveInput
    have _ := hn.comp hκX
    have _ := hw.comp hκX
    have _ := hmatX
    have _ := hhistX
    realize_ppt
  have hidx := ComputableInPolyTime.finite_cases (output := encUnary) (tag := _)
    (tagEncoding := encIdx) (branch := fun idx _ => idx.2.val) hft fun _ => .const _
  have hprep : ComputableInPolyTime
      (fun y : ((ℕ × List Bool) × List (List Bool)) × List Bool =>
        (y.1.1.1, extractSimplePIRCRSWord c (n y.1.1.1) (w y.1.1.1) y.1.1.2, [], [],
          y.1.2 ++ [extractSimplePIRQueryWord c (n y.1.1.1) (w y.1.1.1) B
              (fs t (y.1.1.1, extractSimplePIRCRSWord c (n y.1.1.1) (w y.1.1.1) y.1.1.2,
                [], [], y.1.2)).2.val y.1.1.2 ++ y.2]))
      encY OfflineOnlineCPIR.encAdaptiveInput := by
    unfold OfflineOnlineCPIR.encAdaptiveInput
    have h1 := ComputableInPolyTime.fst encX encBits
    have _ := hn.comp (hκX.comp h1)
    have _ := hw.comp (hκX.comp h1)
    have _ := hmatX.comp h1
    have _ := hhistX.comp h1
    have _ := hidx.comp h1
    have _ := ComputableInPolyTime.snd encX encBits
    realize_ppt
  have hκZ : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × List (List Bool)) × List Bool) × List (List Bool) =>
        z.1.1.1.1)
      encZ encUnary :=
    hκX.comp ((ComputableInPolyTime.fst encX encBits).comp
      (ComputableInPolyTime.fst encY (encList encBits)))
  have hadvPrep : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × List (List Bool)) × List Bool) × List (List Bool) =>
        (z.1.1.1.1, OfflineOnlineCPIR.encServerViewWords
          (extractSimplePIRCRSWord c (n z.1.1.1.1) (w z.1.1.1.1) z.1.1.1.2, [], [], z.2)))
      encZ encP := by
    unfold OfflineOnlineCPIR.encServerViewWords
    have _ := hn.comp hκZ
    have _ := hw.comp hκZ
    have _ := hmatX.comp ((ComputableInPolyTime.fst encX encBits).comp
      (ComputableInPolyTime.fst encY (encList encBits)))
    have _ := ComputableInPolyTime.snd encY (encList encBits)
    realize_ppt
  exact hhist.bind_with (hct.bind_with ((htail.preprocess hprep).bind_with
    (hAdv.on.preprocess hadvPrep)))

/-- Distributional equality between `hintlessStepLWEWordDistinguisher` on serialized `LWE`
augmented matrices and `hintlessStepLWEDist` with approximate simulator/tail. -/
theorem eval_hintlessStepLWEWordDistinguisher_eq {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B numQueries κ : ℕ}
    {strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries}
    {fs : (k : Fin numQueries) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (setupWire hintWire : List Bool) (hist : Fin k.val → List Bool),
      fs k (κ, Cslib.Matrix.toBinary A, setupWire, hintWire, List.ofFn hist) =
        strat.choose k A setupWire hintWire hist)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) (b : Fin c → ZMod (2 ^ w κ)) :
    ProbComp.eval (hintlessStepLWEWordDistinguisher n w η m Q η_rlwe r c B numQueries fs t Adv κ
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))) =
      ProbComp.eval (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries strat
        (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
        (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ)
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v))
        t A b) := by
  have hQeq : t.val + 1 + (numQueries - (t.val + 1)) = numQueries := by omega
  have hrep : ProbComp.eval (OracleComp.replicate t.val
      (hintlessSimQueryWordSamp (n κ) (w κ) (m κ) (Q κ) c κ)) =
      (ProbComp.eval (OfflineOnlineCPIR.runIdealLoop
        (hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) t.val)).map List.ofFn := by
    rw [OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop]
    congr 1
    induction t.val with
    | zero => simp [OfflineOnlineCPIR.runIdealLoop]
    | succ k ih =>
      simp only [OfflineOnlineCPIR.runIdealLoop, pmf_norm, ih, eval_hintlessSimQueryWordSamp_eq]
  simp only [hintlessStepLWEWordDistinguisher, hintlessStepLWEDist, extractSimplePIRCRSWord_eq,
    pmf_norm, hrep]
  refine congrArg (ProbComp.eval _).bind (funext fun hist => ?_)
  refine congrArg (ProbComp.eval _).bind (funext fun ctSWord => ?_)
  have hsnoc : List.ofFn hist ++
      [extractSimplePIRQueryWord c (n κ) (w κ) B
          (fs t (κ, Cslib.Matrix.toBinary A, [], [], List.ofFn hist)).2.val
          (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) ++ ctSWord] =
      List.ofFn (Fin.snoc hist (LWE.serializeSecret
        (b + fun k => if k = (strat.choose t A [] [] hist).2 then lweBlockScale (w κ) B else 0) ++
        ctSWord)) := by
    rw [hfs t A [] [] hist, extractSimplePIRQueryWord_eq, List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsnoc, OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn
    (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) (crs := A)
    (crsWord := Cslib.Matrix.toBinary A) (hintWire := [])
    (fun i => eval_hintlessQueryWordSamp_eq A i) (fun k h => hfs k A [] [] h)
    (t.val + 1) (numQueries - (t.val + 1)) hQeq.le _]
  simp only [pmf_norm, OfflineOnlineCPIR.encodeMultiQueryServerView, Cslib.Matrix.encBinary]
  refine congrArg (ProbComp.eval _).bind (funext fun qs => ?_)
  rw [OfflineOnlineCPIR.ofFn_cast_eq hQeq qs]
  rfl

private theorem hintlessStep_bridge_mlweReal {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    Game.advantage
        (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B) sim Adv t))
        (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
          (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
          (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries strat
            (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
            sim Adv t)) ≤
      (((numQueries - (t.val + 1)) * ((1 + n κ) * 2 ^ m κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, hintlessStepMLWEDist, pmf_norm]
  refine CloseTo.bind_right _ fun s_r _ => CloseTo.bind_right _ fun e_r _ =>
    CloseTo.bind_right _ fun A_r _ => CloseTo.bind_right _ fun A _ =>
    CloseTo.bind_right _ fun hist _ => CloseTo.bind_right _ fun s _ =>
    CloseTo.bind_right _ fun e _ => ?_
  have hs := closeTo_runStatelessSuffix_approx A [] [] strat
    (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B A)
    (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ A)
    (fun i => closeTo_hintlessQueryWordLaw_approx _ _ _ _ _ _ _ _ _ A i)
    (t.val + 1) (numQueries - (t.val + 1)) (by omega)
    (Fin.snoc hist (serializeHintlessQueryFixed
      (P := { r := r, c := c, n := n κ, B := B, w := w κ, m := m κ, Q := Q κ })
      ⟨simplePIROnlineQuery B A s e (strat.choose t A [] [] hist).2,
        moduleLWEPairToRLWECtVecOf (w κ) (fun k => (s k).valMinAbs)
          (A_r, ModuleLWE.sample A_r s_r e_r)⟩))
  refine (hs.bind_left _).mono ?_
  push_cast [Nat.cast_mul, mul_div_assoc]
  exact le_rfl

private theorem hintlessStep_bridge_mid {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (qLawTail : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) →
      Fin r × Fin c → ProbComp (List Bool))
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    Game.advantage
        (hintlessStepMidGame n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim
          ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
            ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
              (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) Adv t)
        (hintlessStepMidGame n w η m Q η_rlwe r c B κ numQueries strat qLawTail sim
          (sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ) Adv t) ≤
      (((2 * n κ * 2 ^ m κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  have hct : ProbComp.eval ((serializeRLWECtVecFixed ∘ rlweCtVecOfCoeffs) <$>
      ProbComp.uniform ((Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)) ×
        (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))) =
      (uniformRLWECtVecLaw (n κ) (2 ^ m κ) (Q κ)).map serializeRLWECtVecFixed := by
    simp only [uniformRLWECtVecLaw, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
  unfold hintlessStepMidGame
  simp only [ProbComp.eval_bind]
  refine CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ =>
    CloseTo.bind_right _ fun _ _ => CloseTo.bind_right _ fun _ _ => ?_
  rw [hct]
  exact (closeTo_exact_approxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ).bind_left _

private theorem hintlessStep_bridge_lweRandom {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B κ numQueries : ℕ} {D : Fin r × Fin c → Fin (2 ^ B)}
    (strat : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
    (sim : ProbComp (List Bool))
    (Adv : ServerView
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries → ProbComp Bool)
    (t : Fin numQueries) :
    Game.advantage
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ)
          (fun _ => sim) Adv t true)
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries strat
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => sim) Adv t true) ≤
      (((numQueries - (t.val + 1)) * ((1 + n κ) * 2 ^ m κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ := by
  refine Game.closeTo_iff_advantage_le.mp ?_
  simp only [OfflineOnlineCPIR.hybridStepGame, hintlessPIROfflineOnline, ↓reduceIte, pmf_norm,
    ProbComp.eval_pure]
  refine CloseTo.bind_right _ fun A _ => CloseTo.bind_right _ fun hist _ =>
    CloseTo.bind_right _ fun q_t _ => ?_
  have hs := closeTo_runStatelessSuffix_approx A [] [] strat
    (hintlessApproxQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ A)
    (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B A)
    (fun i => (closeTo_hintlessQueryWordLaw_approx _ _ _ _ _ _ _ _ _ A i).symm)
    (t.val + 1) (numQueries - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  refine (hs.bind_left _).mono ?_
  push_cast [Nat.cast_mul, mul_div_assoc]
  exact le_rfl

private theorem hintlessPIROfflineOnline_step_negligible {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B numQueries : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool) (D : Fin r × Fin c → Fin (2 ^ B))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWE n (fun _ => 1) (fun κ => 2 ^ m κ) Q
      (fun κ => hintlessRLWEPolyNoise (2 ^ m κ) (Q κ) (η_rlwe κ)))
    (strat : ∀ κ, AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
      numQueries)
    (hstrat : OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx strat)
    (t : Fin numQueries) (Adv : Crypto.Distinguisher) (hAdv : IsPPT encBool Adv) :
    Negligible (fun κ =>
      Game.advantage
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t false)
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ)
          (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
            (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t true)) := by
  choose fs hfs_pt hfs_eq using hstrat
  let encCRS (κ : ℕ) := Cslib.Matrix.encBinary c (n κ) (w κ)
  let AdvV (κ : ℕ) (v : ServerView (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
      numQueries) :=
    Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
      (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) encCRS v)
  let sim (κ : ℕ) := hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ
  let aqL (κ : ℕ) :=
    hintlessApproxQueryWordLaw (r := r) (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B κ
  let approxCT (κ : ℕ) := sampleApproxRLWECtVecFixed (n κ) (2 ^ m κ) (Q κ) κ
  have hHop1 : Negligible (fun κ => Game.advantage
      (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (AdvV κ) t))
      (ModuleLWE.randomGame
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (AdvV κ) t))) := by
    have hMLWE' := ((decisionModuleLWE_iff_decisionModuleLWEWith _ _ _ _ _).mp hMLWE).encoded
      (hintlessStepMLWEWordDistinguisher n w η m Q η_rlwe r c B numQueries fs t Adv)
      (isPPT_hintlessStepMLWEWordDistinguisher (B := B) encIdx hn hw hη hd hQ hη_rlwe hfs_pt t
        hAdv)
    simpa only [ModuleLWE.distinguishingGame_realEnsemble,
      ModuleLWE.distinguishingGame_uniformEnsemble,
      ModuleLWE.Distinguisher.ofWords, ModuleLWE.realGame, ModuleLWE.randomGame,
      ModuleLWE.eval_realExperiment, ModuleLWE.eval_randomExperiment, hintlessRLWEErrorLaw,
      eval_hintlessStepMLWEWordDistinguisher_eq (fun k A s hw h => hfs_eq k _ A s hw h) t Adv]
      using hMLWE'
  have hHop2 : Negligible (fun κ => Game.advantage
      (LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (approxCT κ) (AdvV κ) t))
      (LWE.randomGame
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (approxCT κ) (AdvV κ) t))) := by
    have hLWE' := hLWE.encoded
      (hintlessStepLWEWordDistinguisher n w η m Q η_rlwe r c B numQueries fs t Adv)
      (isPPT_hintlessStepLWEWordDistinguisher (B := B) encIdx hn hw hη hd hQ hη_rlwe hfs_pt t
        hAdv)
    simpa only [LWE.distinguishingGame_realEnsemble, LWE.distinguishingGame_uniformEnsemble,
      LWE.Distinguisher.ofWords, LWE.realGame, LWE.randomGame,
      LWE.eval_realExperiment, LWE.eval_randomExperiment,
      eval_hintlessStepLWEWordDistinguisher_eq (fun k A s hw h => hfs_eq k _ A s hw h) t Adv]
      using hLWE'
  have hbound (κ : ℕ) : Game.advantage
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => sim κ) (AdvV κ) t false)
        ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
          (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
          (fun _ => sim κ) (AdvV κ) t true) ≤
      ((((numQueries - (t.val + 1)) * ((1 + n κ) * 2 ^ m κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) +
        Game.advantage
          (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
            (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
            (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (AdvV κ) t))
          (ModuleLWE.randomGame
            (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (AdvV κ) t)) +
        (((2 * n κ * 2 ^ m κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) +
        Game.advantage
          (LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
            (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (approxCT κ) (AdvV κ) t))
          (LWE.randomGame
            (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (approxCT κ) (AdvV κ) t)) +
        ((((numQueries - (t.val + 1)) * ((1 + n κ) * 2 ^ m κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
    have hb1 : Game.advantage
          ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (fun _ => sim κ) (AdvV κ) t false)
          (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
            (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
            (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (AdvV κ) t)) ≤
        ((((numQueries - (t.val + 1)) * ((1 + n κ) * 2 ^ m κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
      have hb1' := hintlessStep_bridge_mlweReal (strat κ) (sim κ) (AdvV κ) t
      rwa [← eval_hintless_step_mlweReal (D := D)] at hb1'
    have hb2 : Game.advantage
          (ModuleLWE.randomGame
            (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (AdvV κ) t))
          (LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
            (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (approxCT κ) (AdvV κ) t)) ≤
        (((2 * n κ * 2 ^ m κ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) := by
      have hb2' := hintlessStep_bridge_mid (strat κ) (aqL κ) (sim κ) (AdvV κ) t
      rwa [eval_hintlessStepMidGame_eq_mlweRandom, eval_hintlessStepMidGame_eq_lweReal] at hb2'
    have hb3 : Game.advantage
          (LWE.randomGame
            (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
              (approxCT κ) (AdvV κ) t))
          ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
            (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
            (fun _ => sim κ) (AdvV κ) t true) ≤
        ((((numQueries - (t.val + 1)) * ((1 + n κ) * 2 ^ m κ) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ) := by
      have hb3' := hintlessStep_bridge_lweRandom (D := D) (strat κ) (sim κ) (AdvV κ) t
      rw [show sim κ = hintlessSimOf c (w κ) (approxCT κ) from rfl,
        eval_hintless_step_lweRandom (D := D)] at hb3'
      exact hb3'
    have htr1 := Game.advantage_triangle
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
        (fun _ => sim κ) (AdvV κ) t false)
      (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (AdvV κ) t))
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
        (fun _ => sim κ) (AdvV κ) t true)
    have htr2 := Game.advantage_triangle
      (ModuleLWE.realGame (PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
        (hintlessRLWEErrorLaw (n κ) (2 ^ m κ) (Q κ) (η_rlwe κ))
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (AdvV κ) t))
      (ModuleLWE.randomGame
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (AdvV κ) t))
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
        (fun _ => sim κ) (AdvV κ) t true)
    have htr3 := Game.advantage_triangle
      (ModuleLWE.randomGame
        (hintlessStepMLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (AdvV κ) t))
      (LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (approxCT κ) (AdvV κ) t))
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
        (fun _ => sim κ) (AdvV κ) t true)
    have htr4 := Game.advantage_triangle
      (LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
        (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (approxCT κ) (AdvV κ) t))
      (LWE.randomGame
        (hintlessStepLWEDist n w η m Q η_rlwe r c B κ numQueries (strat κ) (aqL κ) (sim κ)
          (approxCT κ) (AdvV κ) t))
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
        (fun _ => sim κ) (AdvV κ) t true)
    have h4 := htr4.trans (add_le_add le_rfl hb3)
    have h3 := htr3.trans (add_le_add hb2 h4)
    have h2 := htr2.trans (add_le_add le_rfl h3)
    have h1 := htr1.trans (add_le_add hb1 h2)
    simpa only [add_assoc] using h1
  exact negligible_of_le
    ((((((by negligible : Negligible _).add hHop1).add (by negligible)).add hHop2).add
      (by negligible))) hbound

/-- **Asymptotic uniform strict-PPT multi-query adaptive privacy of `hintlessPIROfflineOnline`**:
under `DecisionLWE` with `c` samples and centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, rank-1
`DecisionModuleLWE` with centered-binomial error `hintlessRLWEPolyNoise (2 ^ m κ) (Q κ) (η_rlwe κ)`,
and zero circular-security assumptions, `hintlessPIROfflineOnline` satisfies
`IsMultiQueryCompPrivate` for every fixed `(r, c, B)`, database `D`, query count `numQueries`, and
index encoding `encIdx`. -/
theorem isMultiQueryCompPrivate_hintlessPIROfflineOnline {n w η m Q η_rlwe : ℕ → ℕ}
    [∀ κ, NeZero (Q κ)] {r c B : ℕ} (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWE n (fun _ => 1) (fun κ => 2 ^ m κ) Q
      (fun κ => hintlessRLWEPolyNoise (2 ^ m κ) (Q κ) (η_rlwe κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hη_rlwe : ComputableInPolyTime η_rlwe encUnary encUnary)
    (D : Fin r × Fin c → Fin (2 ^ B)) (numQueries : ℕ) :
    (hintlessPIROfflineOnline n w η m Q η_rlwe r c B).IsMultiQueryCompPrivate
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx D numQueries := by
  intro strat₀ strat₁ h0 h1 Adv hAdv
  let encCRS (κ : ℕ) := Cslib.Matrix.encBinary c (n κ) (w κ)
  let AdvV (κ : ℕ) (v : ServerView (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
      numQueries) :=
    Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
      (P := hintlessPIROfflineOnline n w η m Q η_rlwe r c B) encCRS v)
  let stepAdv (strat : ∀ κ, AdaptiveQueryStrategy
      (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ numQueries)
      (t : Fin numQueries) (κ : ℕ) : ℝ≥0 :=
    Game.advantage
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
        (fun _ => hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) (AdvV κ) t false)
      ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).hybridStepGame κ D numQueries (strat κ)
        (hintlessQueryWordLaw (n κ) (w κ) (η κ) (m κ) (Q κ) (η_rlwe κ) c B)
        (fun _ => hintlessApproxSimQueryWord (n κ) (w κ) (m κ) (Q κ) c κ) (AdvV κ) t true)
  have hbound (κ : ℕ) :
      Game.advantage
          (distinguishingGame
            ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryServerView
              κ D numQueries (strat₀ κ))).map
              (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ))
          (distinguishingGame
            ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryServerView
              κ D numQueries (strat₁ κ))).map
              (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ)) ≤
          (∑ t : Fin numQueries, stepAdv strat₀ t κ) +
            (∑ t : Fin numQueries, stepAdv strat₁ t κ) := by
    have hbind (st : AdaptiveQueryStrategy (hintlessPIROfflineOnline n w η m Q η_rlwe r c B) κ
        numQueries) :
        distinguishingGame
            ((ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryServerView
              κ D numQueries st)).map
              (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ) =
          (ProbComp.eval ((hintlessPIROfflineOnline n w η m Q η_rlwe r c B).multiQueryServerView
            κ D numQueries st)).bind fun v => ProbComp.eval (AdvV κ v) := by
      rw [distinguishingGame_eq_bind]
      simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
      rfl
    rw [hbind (strat₀ κ), hbind (strat₁ κ)]
    exact OfflineOnlineCPIR.stateless_multiQueryAdvantage_le
      (hintlessPIROfflineOnline_stateless n w η m Q η_rlwe r c B κ)
  have hsum₀ : Negligible (fun κ => ∑ t : Fin numQueries, stepAdv strat₀ t κ) := by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun t _ =>
      hintlessPIROfflineOnline_step_negligible encIdx D hn hw hη hd hQ hη_rlwe hLWE hMLWE
        strat₀ h0 t Adv hAdv
  have hsum₁ : Negligible (fun κ => ∑ t : Fin numQueries, stepAdv strat₁ t κ) := by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun t _ =>
      hintlessPIROfflineOnline_step_negligible encIdx D hn hw hη hd hQ hη_rlwe hLWE hMLWE
        strat₁ h1 t Adv hAdv
  exact negligible_of_le (hsum₀.add hsum₁) hbound

end Cslib.Crypto.Protocols.PIR.Computational
