/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.LWE
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CenteredBinomial
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Offline-Hint SimplePIR Instantiation of `OfflineOnlineCPIR`

Instantiates the unified `OfflineOnlineCPIR` interface with true offline-hint SimplePIR
(motivated by [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], tracked under `#12909`):

* **CRS**: uniform public matrix `A : Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))` (`sampleCRS :=
  LWE.sampleMatrix c (n κ) (w κ)`), database-independent.
* **Client setup upload**: empty (`HasSetupUploadBound 0`).
* **Server preprocessing / DB hint**: deterministic `H = simplePIRHint D A = D * A` sent as
  `Cslib.Matrix.toBinary H` (`HasHintBound (fun κ => r * n κ * w κ)`).
* **Online upload / download**: `c * w κ` bits upload and `r * w κ` bits download per query
  (`HasUploadBound Q (fun κ => c * w κ)` and `HasDownloadBound Q (fun κ => r * w κ)`), independent
  of the LWE secret dimension `n κ`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.simplePIROfflineOnline`: the offline-hint SimplePIR
  `OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B))` protocol.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIRQueryWordLaw`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIRSimQueryWord`: stateless per-query wire law
  and uniform wire simulator on a shared CRS `A`.
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIRStepLWEDist`,
  `Cslib.Crypto.Protocols.PIR.Computational.extractSimplePIRCRSWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.extractSimplePIRQueryWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.computeSimplePIRHintWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.computeSimplePIRQueryWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIRQueryWordSamp`,
  `Cslib.Crypto.Protocols.PIR.Computational.simplePIRStepWordDistinguisher`: word-level LWE
  hybrid reduction components.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.hasSetupUploadBound_simplePIROfflineOnline`,
  `hasHintBound_simplePIROfflineOnline`, `hasUploadBound_simplePIROfflineOnline`,
  `hasDownloadBound_simplePIROfflineOnline`: exact unframed fixed-width wire bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_simplePIROfflineOnline`: unbounded-query
  zero-error correctness (`IsCorrect`, hence `IsCorrectFor Q` for every `Q`).
* `Cslib.Crypto.Protocols.PIR.Computational.simplePIROfflineOnline_multiQueryAdvantage_le`:
  concrete `Q`-query adaptive privacy bound on the **shared CRS `A`**, bounding
  `multiQueryAdvantage` by `2 * Q` single-sample `LWE.advantage` terms.
* `Cslib.Crypto.Protocols.PIR.Computational.isMultiQueryCompPrivate_simplePIROfflineOnline`:
  asymptotic uniform strict-PPT `Q`-query adaptive privacy under `DecisionLWE`.

## Scope and modeling boundaries

* **Security model**: Models an honest-but-curious server observing `ServerView`
  `(A, [], Cslib.Matrix.toBinary (simplePIRHint D A), (q_0, ..., q_{Q-1}))` on a single shared
  public matrix `A`; malicious servers and verifiable PIR are outside scope.
* **Fixed parameters and deterministic strategies**: Database dimensions `(r, c, B)`, database `D`,
  and query count `Q` are fixed outside `κ`, and adaptive query selection uses deterministic
  `AdaptiveQueryStrategy` maps observing `(crs, setupUploadWire, hintWire, priorQueryWires)`
  without shared random coins with the server distinguisher.
* **Shared distribution**: Correctness (`isCorrect_simplePIROfflineOnline`) and multi-query
  adaptive privacy (`simplePIROfflineOnline_multiQueryAdvantage_le`,
  `isMultiQueryCompPrivate_simplePIROfflineOnline`) are proved on the exact same
  `simplePIROfflineOnline` execution trace.
* **Original formalization**: Concrete wire layout, multi-query adaptive reduction, and uniform
  strict-PPT lift are original formalizations motivated by
  [HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023] and [Regev2009] (no internal theorem
  numbering from external papers is claimed); growing database/query families and honest-party
  machine runtime certificates remain tracked under `#12909`.

## References

* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
* [O. Regev, *On lattices, learning with errors, random linear codes, and
  cryptography*][Regev2009], JACM 56(6) (2009), Article 34.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal

/-! ### 1. Row-Vector Uniform Bit Equivalence -/

private def rowVecBitsEquiv (m w : ℕ) : (Fin m → ZMod (2 ^ w)) ≃ (Fin (m * w) → Bool) where
  toFun v k := (LWE.serializeSecret v)[k.val]'(by
    simpa [LWE.serializeSecret, Cslib.Matrix.length_toBinary] using k.isLt)
  invFun b := LWE.decodeSecret m w (List.ofFn b)
  left_inv v := by
    have h : List.ofFn (fun k : Fin (m * w) =>
        (LWE.serializeSecret v)[k.val]'(by
          simpa [LWE.serializeSecret, Cslib.Matrix.length_toBinary] using k.isLt)) =
        LWE.serializeSecret v :=
      List.ext_getElem (by simp [LWE.serializeSecret, Cslib.Matrix.length_toBinary])
        fun i _ _ => by simp
    dsimp only
    rw [h, LWE.decode_serializeSecret]
  right_inv b := by
    have hlen : (List.ofFn b).length = 1 * m * w := by simp
    have hmat : (fun _ : Fin 1 => LWE.decodeSecret m w (List.ofFn b)) =
        Cslib.Matrix.ofBinary 1 m w (List.ofFn b) := by
      ext i j
      rw [Fin.eq_zero i]
      rfl
    have h : LWE.serializeSecret (LWE.decodeSecret m w (List.ofFn b)) = List.ofFn b := by
      rw [LWE.serializeSecret, hmat, Cslib.Matrix.toBinary_ofBinary hlen]
    funext k
    simp [h]

theorem map_toBinary_rowVec_uniform (m w : ℕ) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ w))).map LWE.serializeSecret =
      BitString.uniformList (m * w) := by
  have hfun : (LWE.serializeSecret : (Fin m → ZMod (2 ^ w)) → List Bool) =
      List.ofFn ∘ rowVecBitsEquiv m w := by
    funext v
    exact (List.ext_getElem (by simp [LWE.serializeSecret, Cslib.Matrix.length_toBinary])
      fun i _ _ => by simp [rowVecBitsEquiv]).symm
  rw [hfun, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (rowVecBitsEquiv m w)]
  rfl

theorem map_ofRowWord_uniformList (m w : ℕ) :
    (BitString.uniformList (m * w)).map (LWE.decodeSecret m w) =
      PMF.uniformOfFintype (Fin m → ZMod (2 ^ w)) := by
  rw [← map_toBinary_rowVec_uniform m w, PMF.map_comp]
  simp only [Function.comp_def, LWE.decode_serializeSecret, ← Function.id_def, PMF.map_id]

/-! ### 2. Offline-Hint SimplePIR Protocol Definition -/

/-- True offline-hint SimplePIR instantiated as an `OfflineOnlineCPIR` protocol:
* `CRS`: public `c × n` matrix `A` over `ZMod (2 ^ w)` (`LWE.sampleMatrix`).
* `clientSetup`: empty (`0` setup upload bits).
* `serverPreprocess`: deterministic database-dependent offline hint `H = D * A` (`r * n * w`
  bits).
* `query` / `answer` / `reconstruct`: online `c * w` upload, `r * w` download, and rounding
  reconstruction via `LWE.simplePIROnline*`. -/
@[expose] noncomputable def simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B : ℕ) :
    OfflineOnlineCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  CRS κ := _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))
  ClientSetupState _ := Unit
  ServerState _ := Unit
  ClientState κ :=
    _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)) ×
      _root_.Matrix (Fin r) (Fin (n κ)) (ZMod (2 ^ w κ))
  QueryState κ := Fin (n κ) → ZMod (2 ^ w κ)
  sampleCRS κ := LWE.sampleMatrix c (n κ) (w κ)
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ D A _ := ((), Cslib.Matrix.toBinary (simplePIRHint D A))
  clientInit κ _ A hintWire := (A, Cslib.Matrix.ofBinary r (n κ) (w κ) hintWire)
  query κ cst idx := do
    let s ← LWE.sampleVector (n κ) (w κ)
    let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial (η κ))
    return (cst, s, LWE.serializeSecret (simplePIROnlineQuery B cst.1 s e idx.2))
  answer κ D _ qWord :=
    ((), LWE.serializeSecret (simplePIROnlineAnswer D (LWE.decodeSecret c (w κ) qWord)))
  reconstruct κ idx cst s aWord :=
    simplePIROnlineReconstruct B cst.2 s (LWE.decodeSecret r (w κ) aWord) idx.1

/-! ### 3. Concrete Wire Communication Bounds -/

/-- `simplePIROfflineOnline` sends `0` client-to-server offline setup upload bits. -/
theorem hasSetupUploadBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasSetupUploadBound 0 := by
  intro κ crs cst0 setupWire _ hsetup
  simp only [simplePIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hsetup
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hsetup)).2]

/-- `simplePIROfflineOnline` sends `r * n κ * w κ` offline database-hint bits. -/
theorem hasHintBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasHintBound (fun κ => r * n κ * w κ) := by
  intro κ D crs cst0 setupWire _ _
  simp [simplePIROfflineOnline, Cslib.Matrix.length_toBinary]

private theorem simplePIROfflineOnline_wireBounds (n w η : ℕ → ℕ) (r c B Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasUploadBound Q (fun κ => c * w κ) ∧
      (simplePIROfflineOnline n w η r c B).HasDownloadBound Q (fun κ => r * w κ) := by
  have htrace : ∀ κ D (is : Fin Q → Fin r × Fin c)
      (tr : ExecutionTrace (simplePIROfflineOnline n w η r c B) κ Q),
      tr ∈ (ProbComp.eval ((simplePIROfflineOnline n w η r c B).runTrace κ D Q is)).support →
      ∀ k : Fin Q, (tr.queryWires k).length ≤ c * w κ ∧ (tr.answerWires k).length ≤ r * w κ := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨A, _, r1, _, st, hst, rfl⟩
    have hb := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (B_up := c * w κ) (B_down := r * w κ)
      (fun _ _ _ _ _ _ _ qW hq => by
        simp only [simplePIROfflineOnline] at hq
        supp_cases hq with ⟨s, _, e, _, rfl, rfl, rfl⟩
        simp [simplePIROfflineOnline, LWE.serializeSecret, Cslib.Matrix.length_toBinary])
      Q le_rfl st hst
    exact fun k => ⟨hb.1 k, hb.2 k⟩
  exact ⟨fun κ D is tr htr k => (htrace κ D is tr htr k).1,
    fun κ D is tr htr k => (htrace κ D is tr htr k).2⟩

/-- `simplePIROfflineOnline` uploads `c * w κ` bits per online query (independent of `n κ`). -/
theorem hasUploadBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasUploadBound Q (fun κ => c * w κ) :=
  (simplePIROfflineOnline_wireBounds n w η r c B Q).1

/-- `simplePIROfflineOnline` downloads `r * w κ` bits per online query (independent of `n κ`). -/
theorem hasDownloadBound_simplePIROfflineOnline (n w η : ℕ → ℕ) (r c B Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).HasDownloadBound Q (fun κ => r * w κ) :=
  (simplePIROfflineOnline_wireBounds n w η r c B Q).2

/-! ### 4. Unbounded-Query Exact Correctness -/

/-- **Unbounded-query zero-error correctness of `simplePIROfflineOnline`**: whenever
`B < w κ` and `2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ` for every `κ`, every supported
`Q`-query execution reconstructs `D (is k)` for every slot `k : Fin Q`. -/
theorem isCorrect_simplePIROfflineOnline {n w η : ℕ → ℕ} {r c B : ℕ}
    (h : ∀ κ, B < w κ ∧ 2 ^ (B + 1) * (c * (2 ^ B - 1) * η κ) < 2 ^ w κ) :
    (simplePIROfflineOnline n w η r c B).IsCorrect := by
  intro Q
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨A, _, r1, hr1, st, hst, rfl⟩
  simp only [simplePIROfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr1
  rcases Set.mem_singleton_iff.mp hr1 with rfl
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := simplePIROfflineOnline n w η r c B)
    (Inv := fun _ cst _ => cst = (A, simplePIRHint D A))
    (by simp [simplePIROfflineOnline, Cslib.Matrix.ofBinary_toBinary])
    (fun k hk cst sst qs hInv cst' qst qW hq => by
      rcases hInv with rfl
      simp only [simplePIROfflineOnline] at hq
      supp_cases hq with ⟨s, _, e, he, rfl, rfl, rfl⟩
      have heBound : ∀ m, (e m).natAbs ≤ η κ := fun m =>
        (ProbComp.mem_support_sampleCenteredBinomial_iff (η κ) (e m)).mp
          ((ProbComp.mem_support_replicateFin_iff _ _ _).mp he m)
      dsimp only [simplePIROfflineOnline]
      rw [LWE.decode_serializeSecret, LWE.decode_serializeSecret]
      refine ⟨rfl, ?_⟩
      exact simplePIROnline_correct D A qst e _ _ (h κ).1 heBound (h κ).2)
    Q le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

/-! ### 5. Concrete Adaptive `Q`-Query Privacy on Shared CRS `A` -/

/-- Stateless per-query wire sampler for `simplePIROfflineOnline` on public matrix `A`. -/
@[expose] noncomputable def simplePIRQueryWordLaw {r : ℕ} (n w η c B : ℕ)
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (idx : Fin r × Fin c) :
    ProbComp (List Bool) := do
  let s ← LWE.sampleVector n w
  let e ← OracleComp.replicateFin c (ProbComp.sampleCenteredBinomial η)
  return LWE.serializeSecret (simplePIROnlineQuery B A s e idx.2)

/-- Index-independent uniform query wire simulator for `simplePIROfflineOnline`. -/
@[expose] noncomputable def simplePIRSimQueryWord (c w : ℕ) : ProbComp (List Bool) :=
  LWE.serializeSecret <$> LWE.sampleVector c w

theorem eval_simplePIRSimQueryWord_eq_sampleList (c w : ℕ) :
    ProbComp.eval (simplePIRSimQueryWord c w) = ProbComp.eval (BitString.sampleList (c * w)) := by
  simp only [simplePIRSimQueryWord, ProbComp.eval_map, LWE.eval_sampleVector,
    BitString.eval_sampleList, map_toBinary_rowVec_uniform]

private theorem simplePIROfflineOnline_stateless (n w η : ℕ → ℕ) (r c B κ : ℕ) :
    ∀ (crs : (simplePIROfflineOnline n w η r c B).CRS κ)
      (cst0 : (simplePIROfflineOnline n w η r c B).ClientSetupState κ)
      (_setupWire hintWire : List Bool) (idx : Fin r × Fin c),
      let cst := (simplePIROfflineOnline n w η r c B).clientInit κ cst0 crs hintWire
      (ProbComp.eval ((simplePIROfflineOnline n w η r c B).query κ cst idx)).map
          (fun (cst', _, qW) => (cst', qW)) =
        (ProbComp.eval (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B crs idx)).map
          (fun qW => (cst, qW)) := by
  intro crs cst0 _setupWire hintWire idx
  simp [simplePIROfflineOnline, simplePIRQueryWordLaw, pmf_norm]

/-- Single-slot LWE hybrid distinguisher on shared CRS `A` and fixed database `D` for slot
`t : Fin Q`. -/
@[expose] noncomputable def simplePIRStepLWEDist (n w η : ℕ → ℕ) (r c B κ Q : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B))
    (strat : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
    (Adv : OfflineOnlineCPIR.ServerView (simplePIROfflineOnline n w η r c B) κ Q → ProbComp Bool)
    (t : Fin Q)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
    (b : Fin c → ZMod (2 ^ w κ)) : ProbComp Bool := do
  let hintWire := Cslib.Matrix.toBinary (simplePIRHint D A)
  let hist ← OfflineOnlineCPIR.runIdealLoop (simplePIRSimQueryWord c (w κ)) t.val
  let idx_t := strat.choose t A [] hintWire hist
  let q_t := LWE.serializeSecret
    (b + fun k => if k = idx_t.2 then lweBlockScale (w κ) B else 0)
  let qs ← OfflineOnlineCPIR.runStatelessSuffix
    (P := simplePIROfflineOnline n w η r c B) A [] hintWire strat
    (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B A)
    (t.val + 1) (Q - (t.val + 1)) (by omega) (Fin.snoc hist q_t)
  Adv ⟨A, [], hintWire, fun k => qs (Fin.cast (by omega) k)⟩

private theorem eval_simplePIR_hybridStepGame_eq_lwe {n w η : ℕ → ℕ} {r c B κ Q : ℕ}
    {D : Fin r × Fin c → Fin (2 ^ B)}
    (strat : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
    (Adv : OfflineOnlineCPIR.ServerView (simplePIROfflineOnline n w η r c B) κ Q → ProbComp Bool)
    (t : Fin Q) (bit : Bool) :
    (simplePIROfflineOnline n w η r c B).hybridStepGame κ D Q strat
        (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B)
        (fun _ => simplePIRSimQueryWord c (w κ)) Adv t bit =
      if bit then
        LWE.randomGame (simplePIRStepLWEDist n w η r c B κ Q D strat Adv t)
      else
        LWE.realGame (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (simplePIRStepLWEDist n w η r c B κ Q D strat Adv t) := by
  have h1 : ProbComp.eval ((simplePIROfflineOnline n w η r c B).sampleCRS κ) =
      PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) :=
    LWE.eval_sampleMatrix c (n κ) (w κ)
  have h2 : ∀ A, ProbComp.eval ((simplePIROfflineOnline n w η r c B).clientSetup κ A) =
      @PMF.pure ((simplePIROfflineOnline n w η r c B).ClientSetupState κ × List Bool) ((), []) :=
    fun _ => ProbComp.eval_pure _
  cases bit
  · simp only [OfflineOnlineCPIR.hybridStepGame, LWE.realGame, LWE.eval_realExperiment,
      simplePIRStepLWEDist, simplePIROfflineOnline, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      h1, h2, ← LWE.eval_errorVector_mod c (w κ) (η κ), simplePIRQueryWordLaw, LWE.eval_sampleVector,
      simplePIROnlineQuery]
    pmf_swap
  · simp only [OfflineOnlineCPIR.hybridStepGame, LWE.randomGame, LWE.eval_randomExperiment,
      simplePIRStepLWEDist, simplePIROfflineOnline, ↓reduceIte, pmf_norm, h1, h2,
      simplePIRSimQueryWord, LWE.eval_sampleVector]
    refine congrArg (PMF.bind _) (funext fun A => ?_)
    conv_rhs => rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun hist => ?_)
    let shift : Fin c → ZMod (2 ^ w κ) :=
      fun k => if k = (strat.choose t A [] (Cslib.Matrix.toBinary (simplePIRHint D A)) hist).2
        then lweBlockScale (w κ) B else 0
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift) fun u => _).symm

/-- **Concrete `Q`-query adaptive privacy bound for `simplePIROfflineOnline` on shared CRS `A`**:
for every database `D`, adaptive strategies `strat₀, strat₁`, and distinguisher `Adv`, the
multi-query adaptive distinguishing advantage is bounded by `2 * Q` single-sample `LWE.advantage`
terms over the shared matrix `A`. -/
theorem simplePIROfflineOnline_multiQueryAdvantage_le (n w η : ℕ → ℕ) (r c B κ Q : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B))
    (strat₀ strat₁ : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
    (Adv : OfflineOnlineCPIR.ServerView (simplePIROfflineOnline n w η r c B) κ Q → ProbComp Bool) :
    (simplePIROfflineOnline n w η r c B).multiQueryAdvantage κ D Q strat₀ strat₁ Adv ≤
      (∑ t : Fin Q,
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (simplePIRStepLWEDist n w η r c B κ Q D strat₀ Adv t)) +
      (∑ t : Fin Q,
        LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (simplePIRStepLWEDist n w η r c B κ Q D strat₁ Adv t)) := by
  have h := OfflineOnlineCPIR.stateless_multiQueryAdvantage_le
    (P := simplePIROfflineOnline n w η r c B) (D := D) (strat₀ := strat₀) (strat₁ := strat₁)
    (sim := fun _ => simplePIRSimQueryWord c (w κ)) (Adv := Adv)
    (simplePIROfflineOnline_stateless n w η r c B κ)
  refine h.trans_eq ?_
  congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [eval_simplePIR_hybridStepGame_eq_lwe strat₀ Adv t false,
      eval_simplePIR_hybridStepGame_eq_lwe strat₀ Adv t true]
    rfl
  · rw [eval_simplePIR_hybridStepGame_eq_lwe strat₁ Adv t false,
      eval_simplePIR_hybridStepGame_eq_lwe strat₁ Adv t true]
    rfl

/-! ### 6. Asymptotic Uniform Strict-PPT Multi-Query Adaptive Privacy -/

/-- Extract the serialized CRS matrix word `Cslib.Matrix.toBinary A` from a serialized LWE
augmented matrix `[b | A]`. -/
@[expose] def extractSimplePIRCRSWord (c n w : ℕ) (matWord : List Bool) : List Bool :=
  (List.range c).flatMap fun row =>
    (List.range n).flatMap fun col =>
      Cslib.BitString.lowBits w (Cslib.Matrix.binaryEntry (n + 1) w matWord row (col + 1))

/-- `extractSimplePIRCRSWord` recovers `Cslib.Matrix.toBinary A` from
`Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)`. -/
theorem extractSimplePIRCRSWord_eq {c n w : ℕ}
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) :
    extractSimplePIRCRSWord c n w (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      Cslib.Matrix.toBinary A := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [extractSimplePIRCRSWord, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val, LWE.binaryEntry_toBinary_augmentedMatrix_succ]

/-- Row-wise raw integer dot product `(D * A)_{i, col}` computed from the serialized CRS word
`crsWord`. -/
@[expose] def simplePIRHintEntry {r c : ℕ} (n w B : ℕ) (D : Fin r × Fin c → Fin (2 ^ B))
    (crsWord : List Bool) (i : Fin r) (col : ℕ) : ℕ :=
  ((List.finRange c).map fun j : Fin c =>
    (D (i, j)).val * Cslib.Matrix.binaryEntry n w crsWord j.val col).sum

/-- Recompute the serialized offline database hint word `Cslib.Matrix.toBinary (simplePIRHint D A)`
in polynomial time from the serialized CRS word `crsWord` and fixed database `D`. -/
@[expose] def computeSimplePIRHintWord {r c B : ℕ} (n w : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B)) (crsWord : List Bool) : List Bool :=
  ((List.finRange r).map fun i : Fin r =>
    (List.range n).flatMap fun col =>
      Cslib.BitString.lowBits w (simplePIRHintEntry n w B D crsWord i col)).flatten

/-- `computeSimplePIRHintWord` matches `Cslib.Matrix.toBinary (simplePIRHint D A)`. -/
theorem computeSimplePIRHintWord_eq {r c B n w : ℕ} (D : Fin r × Fin c → Fin (2 ^ B))
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) :
    computeSimplePIRHintWord n w D (Cslib.Matrix.toBinary A) =
      Cslib.Matrix.toBinary (simplePIRHint D A) := by
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  have hofFn : ∀ {m : ℕ} {α : Type*} (f : Fin m → α),
      (List.finRange m).map f = List.ofFn f := fun f =>
    List.ext_getElem (by simp) fun i _ _ => by simp
  simp only [computeSimplePIRHintWord, hofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  simp only [List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun col => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1
  funext t
  congr 2
  simp only [simplePIRHintEntry, hofFn, List.sum_ofFn, Nat.cast_sum, Nat.cast_mul,
    simplePIRHint, lweDbMatrix, _root_.Matrix.mul_apply, Cslib.Matrix.binaryEntry_toBinary]

/-- Extract and add the block-scaled query offset `Δ · e_j` to column `0` of a serialized LWE
augmented matrix `[b | A]`. -/
@[expose] def extractSimplePIRQueryWord (c n w B j : ℕ) (matWord : List Bool) : List Bool :=
  (List.range c).flatMap fun row =>
    Cslib.BitString.lowBits w
      (Cslib.Matrix.binaryEntry (n + 1) w matWord row 0 +
        if decide (row = j) then 2 ^ (w - B) else 0)

/-- `extractSimplePIRQueryWord` recovers the serialized query vector for
`b + Δ · e_j` from `Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)`. -/
theorem extractSimplePIRQueryWord_eq {c n w B : ℕ}
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (b : Fin c → ZMod (2 ^ w)) (j : Fin c) :
    extractSimplePIRQueryWord c n w B j.val (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b)) =
      LWE.serializeSecret (b + fun k => if k = j then lweBlockScale w B else 0) := by
  rw [LWE.serializeSecret]
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [extractSimplePIRQueryWord, List.flatMap_def, List.map_range_eq_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1
  funext t
  congr 2
  have h0 := LWE.binaryEntry_toBinary_augmentedMatrix_zero A b row
  simp only [Pi.add_apply, lweBlockScale, Nat.cast_add, h0]
  by_cases hrow : row = j
  · subst hrow
    simp
  · have hval : row.val ≠ j.val := fun h => hrow (Fin.ext h)
    simp [hrow, hval]

private def simplePIRRowRes (n w B j : ℕ) (crsWord sWord : List Bool) (eList : List ℤ)
    (row : ℕ) : ℕ :=
  (((((List.range n).map fun col =>
    Cslib.Matrix.binaryEntry n w crsWord row col *
      Cslib.Matrix.binaryEntry n w sWord 0 col).sum : ℕ) +
      eList.getD row 0 +
      ((if decide (row = j) then 2 ^ (w - B) else 0 : ℕ) : ℤ)) % ((2 ^ w : ℕ) : ℤ)).toNat

/-- Word-level executable computation of `LWE.serializeSecret (simplePIROnlineQuery B A s e j)`
from `crsWord`, `sWord`, and error list `eList`. -/
@[expose] def computeSimplePIRQueryWord (n w c B j : ℕ) (crsWord sWord : List Bool)
    (eList : List ℤ) : List Bool :=
  (List.range c).flatMap fun row =>
    Cslib.BitString.lowBits w (simplePIRRowRes n w B j crsWord sWord eList row)

/-- `computeSimplePIRQueryWord` matches `LWE.serializeSecret (simplePIROnlineQuery ...)`. -/
theorem computeSimplePIRQueryWord_eq {n w c B : ℕ}
    (A : _root_.Matrix (Fin c) (Fin n) (ZMod (2 ^ w))) (sWord : List Bool)
    (e : Fin c → ℤ) (j : Fin c) :
    computeSimplePIRQueryWord n w c B j.val (Cslib.Matrix.toBinary A) sWord (List.ofFn e) =
      LWE.serializeSecret (simplePIROnlineQuery B A (LWE.decodeSecret n w sWord) e j) := by
  rw [LWE.serializeSecret]
  conv_rhs => rw [Cslib.Matrix.toBinary_eq]
  simp only [computeSimplePIRQueryWord, List.flatMap_def, List.map_range_eq_ofFn,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun row => ?_))
  rw [Cslib.BitString.lowBits_eq_ofFn_val]
  congr 1
  funext t
  congr 2
  unfold simplePIRRowRes
  rw [List.map_range_eq_ofFn, List.sum_ofFn, ← ZMod.val_intCast, Int.toNat_natCast,
    ZMod.natCast_zmod_val]
  simp only [simplePIROnlineQuery, _root_.Matrix.mulVec, dotProduct,
    Pi.add_apply, lweBlockScale, List.getD_eq_getElem?_getD, List.getElem?_ofFn, row.isLt,
    ↓reduceDIte, Option.getD_some, Int.cast_add, Int.cast_natCast, Nat.cast_sum, Nat.cast_mul,
    LWE.decodeSecret, Cslib.Matrix.ofBinary_apply]
  by_cases hrow : row = j
  · subst hrow
    simp
  · have hval : row.val ≠ j.val := fun h => hrow (Fin.ext h)
    simp [hrow, hval]

/-- Polynomial-time word-level query sampler matching `simplePIRQueryWordLaw`. -/
@[expose] noncomputable def simplePIRQueryWordSamp (n w η : ℕ → ℕ) (r c B : ℕ)
    (κ : ℕ) (crsWord : List Bool) (idx : Fin r × Fin c) : ProbComp (List Bool) := do
  let sWord ← BitString.sampleList (n κ * w κ)
  let eList ← OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η κ))
  return computeSimplePIRQueryWord (n κ) (w κ) c B idx.2.val crsWord sWord eList

/-- `simplePIRQueryWordSamp` has the exact same law as `simplePIRQueryWordLaw` on serialized
CRS matrices. -/
theorem eval_simplePIRQueryWordSamp_eq {n w η : ℕ → ℕ} {r c B κ : ℕ}
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) (idx : Fin r × Fin c) :
    ProbComp.eval (simplePIRQueryWordSamp n w η r c B κ (Cslib.Matrix.toBinary A) idx) =
      ProbComp.eval (simplePIRQueryWordLaw (n κ) (w κ) (η κ) c B A idx) := by
  simp only [simplePIRQueryWordSamp, simplePIRQueryWordLaw, BitString.eval_sampleList,
    ← OracleComp.map_ofFn_replicateFin, LWE.eval_sampleVector,
    ← map_ofRowWord_uniformList (n κ) (w κ), pmf_norm, computeSimplePIRQueryWord_eq]

/-- `extractSimplePIRCRSWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractSimplePIRCRSWord {α : Type} {input : α ↪ List Bool}
    {n w : α → ℕ} {matWord : α → List Bool} (c : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hmat : ComputableInPolyTime matWord input encBits) :
    ComputableInPolyTime
      (fun a => extractSimplePIRCRSWord c (n a) (w a) (matWord a)) input encBits := by
  unfold extractSimplePIRCRSWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range c)) ?_
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst input encUnary))) ?_
  have hn1 := hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hw1 := hw.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hmat1 := hmat.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  realize_ppt

/-- `computeSimplePIRHintWord` is computable in uniform polynomial time for any fixed database `D`. -/
@[fun_prop] theorem computableInPolyTime_computeSimplePIRHintWord {α : Type}
    {input : α ↪ List Bool} {r c B : ℕ} {n w : α → ℕ} {crsWord : α → List Bool}
    (D : Fin r × Fin c → Fin (2 ^ B))
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hcrs : ComputableInPolyTime crsWord input encBits) :
    ComputableInPolyTime
      (fun a => computeSimplePIRHintWord (n a) (w a) D (crsWord a)) input encBits := by
  unfold computeSimplePIRHintWord
  refine ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.mapConst (List.finRange r)
    fun i _ => ?_)
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.range.comp hn) ?_
  refine ComputableInPolyTime.bitsLow (hw.comp (ComputableInPolyTime.fst _ _)) ?_
  refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapConst (List.finRange c)
    fun j _ => ?_)
  have hn1 := hn.comp (ComputableInPolyTime.fst input encUnary)
  have hw1 := hw.comp (ComputableInPolyTime.fst input encUnary)
  have hcrs1 := hcrs.comp (ComputableInPolyTime.fst input encUnary)
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (D (i, j)).val)
    (ComputableInPolyTime.matrixBinaryEntry hn1 hw1 hcrs1
      (ComputableInPolyTime.const j.val) (ComputableInPolyTime.snd input encUnary))

private theorem computableInPolyTime_rowShift {α : Type} {input : α ↪ List Bool}
    {w j : α → ℕ} (B : ℕ)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime
      (fun p : α × ℕ => if decide (p.2 = j p.1) then 2 ^ (w p.1 - B) else 0)
      (encProd input encUnary) encNat := by
  have h1 := ComputableInPolyTime.fst input encUnary
  have hrow := ComputableInPolyTime.snd input encUnary
  have hdec : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = j p.1))
      (encProd input encUnary) encBool := by
    simpa only [Function.comp_def, EmbeddingLike.apply_eq_iff_eq] using
      ComputableInPolyTime.decide_eq' hrow.encoding_comp (hj.comp h1).encoding_comp
  exact ComputableInPolyTime.ite' hdec
    (ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_sub' (hw.comp h1) (ComputableInPolyTime.const B)))
    (ComputableInPolyTime.const 0)

/-- `extractSimplePIRQueryWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_extractSimplePIRQueryWord {α : Type}
    {input : α ↪ List Bool} {n w j : α → ℕ} {matWord : α → List Bool} (c B : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hmat : ComputableInPolyTime matWord input encBits) :
    ComputableInPolyTime
      (fun a => extractSimplePIRQueryWord c (n a) (w a) B (j a) (matWord a)) input encBits := by
  unfold extractSimplePIRQueryWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range c)) ?_
  have h1 := ComputableInPolyTime.fst input encUnary
  have hent := ComputableInPolyTime.matrixBinaryEntry
    (ComputableInPolyTime.unary_add' (hn.comp h1) (ComputableInPolyTime.const 1))
    (hw.comp h1) (hmat.comp h1) (ComputableInPolyTime.snd input encUnary)
    (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.bitsLow (hw.comp h1)
    (ComputableInPolyTime.binary_add' hent (computableInPolyTime_rowShift B hw hj))

/-- `computeSimplePIRQueryWord` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_computeSimplePIRQueryWord {α : Type}
    {input : α ↪ List Bool} {n w j : α → ℕ} {crsWord sWord : α → List Bool}
    {eList : α → List ℤ} (c B : ℕ)
    (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hcrs : ComputableInPolyTime crsWord input encBits)
    (hs : ComputableInPolyTime sWord input encBits)
    (he : ComputableInPolyTime eList input (encList encIntBin)) :
    ComputableInPolyTime
      (fun a => computeSimplePIRQueryWord (n a) (w a) c B (j a) (crsWord a) (sWord a) (eList a))
      input encBits := by
  unfold computeSimplePIRQueryWord
  refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
    (ComputableInPolyTime.const (List.range c)) ?_
  have h1 := ComputableInPolyTime.fst input encUnary
  have hdot : ComputableInPolyTime
      (fun p : α × ℕ => ((List.range (n p.1)).map fun col =>
        Cslib.Matrix.binaryEntry (n p.1) (w p.1) (crsWord p.1) p.2 col *
          Cslib.Matrix.binaryEntry (n p.1) (w p.1) (sWord p.1) 0 col).sum)
      (encProd input encUnary) encNat := by
    simpa only [Function.comp_def, Nat.add_zero] using ComputableInPolyTime.matrixBinaryRowDot
      (hn.comp h1) (hn.comp h1) (hw.comp h1) (hcrs.comp h1) (hs.comp h1)
      (ComputableInPolyTime.snd input encUnary)
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0) (hn.comp h1)
  have heEntry : ComputableInPolyTime (fun p : α × ℕ => (eList p.1).getD p.2 0)
      (encProd input encUnary) encIntBin := by
    have he' := he.comp h1
    realize_ppt
  have hnum := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_add' (ComputableInPolyTime.intBin_natCast.comp hdot) heEntry)
    (ComputableInPolyTime.intBin_natCast.comp (computableInPolyTime_rowShift B hw hj))
  exact ComputableInPolyTime.bitsLow (hw.comp h1)
    (ComputableInPolyTime.intBin_emodNat' hnum
      (ComputableInPolyTime.binary_two_pow.comp (hw.comp h1)))

/-- `simplePIRQueryWordSamp` is uniform strict-PPT. -/
theorem isPPT_simplePIRQueryWordSamp {n w η : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => simplePIRQueryWordSamp n w η r c B p.1 p.2.1 p.2.2) := by
  have hcol : ComputableInPolyTime
      (fun p : ℕ × List Bool × (Fin r × Fin c) => p.2.2.2.val)
      (encProd encUnary (encProd encBits encIdx)) encUnary :=
    ComputableInPolyTime.finite_cases
      (tag := fun p : ℕ × List Bool × (Fin r × Fin c) => p.2.2) (tagEncoding := encIdx)
      (branch := fun idx _ => idx.2.val) (by realize_ppt) fun _ => ComputableInPolyTime.const _
  have hs : IsPPTOn (encProd encUnary (encProd encBits encIdx)) encBits
      (fun p => BitString.sampleList (n p.1 * w p.1)) :=
    ComputableInPolyTime.sampleList (by
      have hn1 := hn.comp (ComputableInPolyTime.fst encUnary (encProd encBits encIdx))
      have hw1 := hw.comp (ComputableInPolyTime.fst encUnary (encProd encBits encIdx))
      realize_ppt)
  have he : IsPPTOn (encProd (encProd encUnary (encProd encBits encIdx)) encBits)
      (encList encIntBin)
      (fun x => OracleComp.replicate c (ProbComp.sampleCenteredBinomial (η x.1.1))) :=
    (ComputableInPolyTime.sampleCenteredBinomial
      (hη.comp (by realize_ppt))).replicate (ComputableInPolyTime.const c)
  have hcomp : ComputableInPolyTime
      (fun y : ((ℕ × List Bool × (Fin r × Fin c)) × List Bool) × List ℤ =>
        computeSimplePIRQueryWord (n y.1.1.1) (w y.1.1.1) c B y.1.1.2.2.2.val
          y.1.1.2.1 y.1.2 y.2)
      (encProd (encProd (encProd encUnary (encProd encBits encIdx)) encBits)
        (encList encIntBin)) encBits :=
    computableInPolyTime_computeSimplePIRQueryWord c B
      (hn.comp (by realize_ppt)) (hw.comp (by realize_ppt)) (hcol.comp (by realize_ppt))
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
  simpa only [simplePIRQueryWordSamp, bind_pure_comp] using hs.bind_with (he.map_with hcomp)

/-- Word-level LWE distinguisher simulating `simplePIRStepLWEDist` in uniform strict-PPT given
encoded `LWE` sample matrix `matWord`. -/
@[expose] noncomputable def simplePIRStepWordDistinguisher (n w η : ℕ → ℕ) (r c B Q : ℕ)
    (D : Fin r × Fin c → Fin (2 ^ B))
    (fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
    (t : Fin Q) (Adv : Crypto.Distinguisher) : Crypto.Distinguisher := fun κ matWord => do
  let crsWord := extractSimplePIRCRSWord c (n κ) (w κ) matWord
  let hintWord := computeSimplePIRHintWord (n κ) (w κ) D crsWord
  let hist ← OracleComp.replicate t.val (BitString.sampleList (c * w κ))
  let idx_t := fs t (κ, crsWord, [], hintWord, hist)
  let q_t := extractSimplePIRQueryWord c (n κ) (w κ) B idx_t.2.val matWord
  let tailFs := List.ofFn fun u : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩
  let qs ← OfflineOnlineCPIR.runStatelessSuffixList
    (simplePIRQueryWordSamp n w η r c B) tailFs κ crsWord [] hintWord (hist ++ [q_t])
  Adv κ (OfflineOnlineCPIR.encServerViewWords (crsWord, [], hintWord, qs))

/-- `simplePIRStepWordDistinguisher` is uniform strict-PPT. -/
theorem isPPT_simplePIRStepWordDistinguisher {n w η : ℕ → ℕ} {r c B Q : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool) (D : Fin r × Fin c → Fin (2 ^ B))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
    (t : Fin Q) {Adv : Crypto.Distinguisher} (hAdv : IsPPT encBool Adv) :
    IsPPT encBool (simplePIRStepWordDistinguisher n w η r c B Q D fs t Adv) := by
  let encP := encProd encUnary encBits
  let encX := encProd encP (encList encBits)
  have hnP := hn.comp (.fst encUnary encBits)
  have hwP := hw.comp (.fst encUnary encBits)
  have hcrs := computableInPolyTime_extractSimplePIRCRSWord c hnP hwP (.snd encUnary encBits)
  have hhint := computableInPolyTime_computeSimplePIRHintWord D hnP hwP hcrs
  have hhist : IsPPTOn encP (encList encBits)
      (fun p => OracleComp.replicate t.val (BitString.sampleList (c * w p.1))) :=
    (ComputableInPolyTime.sampleList (by realize_ppt)).replicate (.const t.val)
  have hnX := hnP.comp (.fst encP (encList encBits))
  have hwX := hwP.comp (.fst encP (encList encBits))
  have hcrsX := hcrs.comp (.fst encP (encList encBits))
  have hhintX := hhint.comp (.fst encP (encList encBits))
  have hft : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List (List Bool) =>
        fs t (x.1.1, extractSimplePIRCRSWord c (n x.1.1) (w x.1.1) x.1.2, [],
          computeSimplePIRHintWord (n x.1.1) (w x.1.1) D
            (extractSimplePIRCRSWord c (n x.1.1) (w x.1.1) x.1.2), x.2))
      encX encIdx := by
    refine (hfs t).comp ?_
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  have hidx := ComputableInPolyTime.finite_cases (output := encUnary) (tag := _)
    (tagEncoding := encIdx) (branch := fun idx _ => idx.2.val) hft fun _ => .const _
  have hqt := computableInPolyTime_extractSimplePIRQueryWord c B hnX hwX hidx
    ((ComputableInPolyTime.snd encUnary encBits).comp (.fst encP (encList encBits)))
  have htail := OfflineOnlineCPIR.isPPT_runStatelessSuffixList
    (qWordSamp := simplePIRQueryWordSamp n w η r c B)
    (isPPT_simplePIRQueryWordSamp (B := B) encIdx hn hw hη)
    (List.ofFn fun u : Fin (Q - (t.val + 1)) => fs ⟨t.val + 1 + u.val, by omega⟩)
    fun f hf => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hf
      exact hfs _
  have hprep : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List (List Bool) =>
        (x.1.1, extractSimplePIRCRSWord c (n x.1.1) (w x.1.1) x.1.2, ([] : List Bool),
          computeSimplePIRHintWord (n x.1.1) (w x.1.1) D
            (extractSimplePIRCRSWord c (n x.1.1) (w x.1.1) x.1.2),
          x.2 ++ [extractSimplePIRQueryWord c (n x.1.1) (w x.1.1) B
            (fs t (x.1.1, extractSimplePIRCRSWord c (n x.1.1) (w x.1.1) x.1.2, [],
              computeSimplePIRHintWord (n x.1.1) (w x.1.1) D
                (extractSimplePIRCRSWord c (n x.1.1) (w x.1.1) x.1.2), x.2)).2.val
            x.1.2]))
      encX OfflineOnlineCPIR.encAdaptiveInput := by
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  have hcrsY := hcrsX.comp (.fst encX (encList encBits))
  have hhintY := hhintX.comp (.fst encX (encList encBits))
  have hadvPrep : ComputableInPolyTime
      (fun y : ((ℕ × List Bool) × List (List Bool)) × List (List Bool) =>
        (y.1.1.1, OfflineOnlineCPIR.encServerViewWords
          (extractSimplePIRCRSWord c (n y.1.1.1) (w y.1.1.1) y.1.1.2, [],
            computeSimplePIRHintWord (n y.1.1.1) (w y.1.1.1) D
              (extractSimplePIRCRSWord c (n y.1.1.1) (w y.1.1.1) y.1.1.2), y.2)))
      (encProd encX (encList encBits)) encP := by
    unfold OfflineOnlineCPIR.encServerViewWords
    realize_ppt
  exact hhist.bind_with ((htail.preprocess hprep).bind_with (hAdv.on.preprocess hadvPrep))

/-- Distributional equality between `simplePIRStepWordDistinguisher` on serialized `LWE` augmented
matrices and `simplePIRStepLWEDist` composed with encoded `ServerView`. -/
theorem eval_simplePIRStepWordDistinguisher_eq {n w η : ℕ → ℕ} {r c B Q κ : ℕ}
    {D : Fin r × Fin c → Fin (2 ^ B)}
    {strat : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q}
    {fs : (k : Fin Q) → ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c}
    (hfs : ∀ k (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ)))
      (setupWire hintWire : List Bool) (hist : Fin k.val → List Bool),
      fs k (κ, Cslib.Matrix.toBinary A, setupWire, hintWire, List.ofFn hist) =
        strat.choose k A setupWire hintWire hist)
    (t : Fin Q) (Adv : Crypto.Distinguisher)
    (A : _root_.Matrix (Fin c) (Fin (n κ)) (ZMod (2 ^ w κ))) (b : Fin c → ZMod (2 ^ w κ)) :
    ProbComp.eval (simplePIRStepWordDistinguisher n w η r c B Q D fs t Adv κ
        (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))) =
      ProbComp.eval (simplePIRStepLWEDist n w η r c B κ Q D strat
        (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView
          (P := simplePIROfflineOnline n w η r c B)
          (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) v)) t A b) := by
  have hQeq : t.val + 1 + (Q - (t.val + 1)) = Q := by omega
  have hrep : ProbComp.eval (OracleComp.replicate t.val (BitString.sampleList (c * w κ))) =
      (ProbComp.eval (OfflineOnlineCPIR.runIdealLoop (simplePIRSimQueryWord c (w κ)) t.val)).map
        List.ofFn := by
    rw [OfflineOnlineCPIR.eval_replicate_eq_ofFn_runIdealLoop]
    congr 1
    induction t.val with
    | zero => simp [OfflineOnlineCPIR.runIdealLoop]
    | succ k ih =>
      simp only [OfflineOnlineCPIR.runIdealLoop, pmf_norm, ih,
        eval_simplePIRSimQueryWord_eq_sampleList]
  simp only [simplePIRStepWordDistinguisher, simplePIRStepLWEDist, extractSimplePIRCRSWord_eq,
    computeSimplePIRHintWord_eq, pmf_norm, hrep]
  refine congrArg (ProbComp.eval _).bind (funext fun hist => ?_)
  have hsnoc : List.ofFn hist ++ [extractSimplePIRQueryWord c (n κ) (w κ) B
      (fs t (κ, Cslib.Matrix.toBinary A, [], Cslib.Matrix.toBinary (simplePIRHint D A),
        List.ofFn hist)).2.val (Cslib.Matrix.toBinary (LWE.augmentedMatrix A b))] =
      List.ofFn (Fin.snoc hist (LWE.serializeSecret
        (b + fun k => if k = (strat.choose t A [] (Cslib.Matrix.toBinary (simplePIRHint D A))
          hist).2 then lweBlockScale (w κ) B else 0))) := by
    rw [hfs t A [] (Cslib.Matrix.toBinary (simplePIRHint D A)) hist,
      extractSimplePIRQueryWord_eq, List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hsnoc, hfs t A [] (Cslib.Matrix.toBinary (simplePIRHint D A)) hist,
    OfflineOnlineCPIR.eval_runStatelessSuffixList_eq_ofFn
      (P := simplePIROfflineOnline n w η r c B) (crs := A) (crsWord := Cslib.Matrix.toBinary A)
      (hintWire := Cslib.Matrix.toBinary (simplePIRHint D A))
      (fun i => eval_simplePIRQueryWordSamp_eq A i)
      (fun k h => hfs k A [] (Cslib.Matrix.toBinary (simplePIRHint D A)) h)
      (t.val + 1) (Q - (t.val + 1)) hQeq.le _]
  simp only [pmf_norm, OfflineOnlineCPIR.encodeMultiQueryServerView, Cslib.Matrix.encBinary]
  refine congrArg (ProbComp.eval _).bind (funext fun qs => ?_)
  rw [OfflineOnlineCPIR.ofFn_cast_eq hQeq qs]
  rfl

/-- **Asymptotic uniform strict-PPT multi-query adaptive privacy of `simplePIROfflineOnline`**:
under `DecisionLWE` with `c` samples and centered-binomial noise `LWE.noiseLaw (w κ) (η κ)`, and
unary-polynomial-time `n, w, η`, `simplePIROfflineOnline` satisfies `IsMultiQueryCompPrivate` for
every database `D`, query count `Q`, and index encoding `encIdx`. -/
theorem isMultiQueryCompPrivate_simplePIROfflineOnline {n w η : ℕ → ℕ} {r c B : ℕ}
    (encIdx : Fin r × Fin c ↪ List Bool)
    (hLWE : DecisionLWE n (fun _ => c) w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (D : Fin r × Fin c → Fin (2 ^ B)) (Q : ℕ) :
    (simplePIROfflineOnline n w η r c B).IsMultiQueryCompPrivate
      (fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)) encIdx D Q := by
  intro strat₀ strat₁ h0 h1 Adv hAdv
  choose fs₀ hfs₀_pt hfs₀_eq using h0
  choose fs₁ hfs₁_pt hfs₁_eq using h1
  let encCRS : ∀ κ, (simplePIROfflineOnline n w η r c B).CRS κ ↪ List Bool :=
    fun κ => Cslib.Matrix.encBinary c (n κ) (w κ)
  let stepAdv (fs : (k : Fin Q) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
      (t : Fin Q) (κ : ℕ) : ℝ≥0 :=
    Game.advantage
      (distinguishingGame (LWE.realEnsemble n (fun _ => c) w
        (fun k => LWE.noiseLaw (w k) (η k)) κ)
        (simplePIRStepWordDistinguisher n w η r c B Q D fs t Adv κ))
      (distinguishingGame (LWE.uniformEnsemble n (fun _ => c) w κ)
        (simplePIRStepWordDistinguisher n w η r c B Q D fs t Adv κ))
  have hStep (fs : (k : Fin Q) →
      ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
      (hfs_pt : ∀ k, ComputableInPolyTime (fs k) OfflineOnlineCPIR.encAdaptiveInput encIdx)
      (t : Fin Q) : Negligible (stepAdv fs t) :=
    hLWE.encoded _ (isPPT_simplePIRStepWordDistinguisher encIdx D hn hw hη hfs_pt t hAdv)
  have hterm (strat : ∀ κ, AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q)
      (fs : (k : Fin Q) →
        ℕ × List Bool × List Bool × List Bool × List (List Bool) → Fin r × Fin c)
      (hfs_eq : ∀ k κ A s hw h,
        fs k (κ, encCRS κ A, s, hw, List.ofFn h) = (strat κ).choose k A s hw h)
      (κ : ℕ) (t : Fin Q) :
      LWE.advantage (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
          (PMF.pi fun _ : Fin c => LWE.noiseLaw (w κ) (η κ))
          (simplePIRStepLWEDist n w η r c B κ Q D (strat κ)
            (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS v)) t) =
        stepAdv fs t κ := by
    dsimp only [stepAdv]
    rw [LWE.distinguishingGame_realEnsemble, LWE.distinguishingGame_uniformEnsemble]
    unfold LWE.advantage LWE.realGame LWE.randomGame LWE.Distinguisher.ofWords
    simp only [LWE.eval_realExperiment, LWE.eval_randomExperiment,
      eval_simplePIRStepWordDistinguisher_eq (fun k A s hw h => hfs_eq k κ A s hw h) t Adv]
    rfl
  have hbound (κ : ℕ) :
      Game.advantage
          (distinguishingGame
            ((ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView κ D Q
              (strat₀ κ))).map (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ))
          (distinguishingGame
            ((ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView κ D Q
              (strat₁ κ))).map (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ)) ≤
        (∑ t : Fin Q, stepAdv fs₀ t κ) + (∑ t : Fin Q, stepAdv fs₁ t κ) := by
    have hbind (st : AdaptiveQueryStrategy (simplePIROfflineOnline n w η r c B) κ Q) :
        distinguishingGame
            ((ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView κ D Q
              st)).map (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS)) (Adv κ) =
          (ProbComp.eval ((simplePIROfflineOnline n w η r c B).multiQueryServerView κ D Q st)).bind
            fun v => ProbComp.eval
              (Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS v)) := by
      rw [distinguishingGame_eq_bind]
      simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    rw [hbind (strat₀ κ), hbind (strat₁ κ)]
    refine (simplePIROfflineOnline_multiQueryAdvantage_le n w η r c B κ Q D (strat₀ κ) (strat₁ κ)
      (fun v => Adv κ (OfflineOnlineCPIR.encodeMultiQueryServerView encCRS v))).trans_eq ?_
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun t _ => hterm strat₀ fs₀ hfs₀_eq κ t)
      (Finset.sum_congr rfl fun t _ => hterm strat₁ fs₁ hfs₁_eq κ t)
  exact negligible_of_le
    ((Negligible.sum Finset.univ fun t _ => hStep fs₀ hfs₀_pt t).add
      (Negligible.sum Finset.univ fun t _ => hStep fs₁ hfs₁_pt t)) hbound

end Cslib.Crypto.Protocols.PIR.Computational
