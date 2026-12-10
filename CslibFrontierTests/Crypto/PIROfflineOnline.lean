/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity & Negative Privacy Tests for `OfflineOnlineCPIR`

External-module client tests for `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnline`,
tracked under `#12909`:

* `witness_simplePIROfflineOnline`: concrete non-vacuity witness for true offline-hint SimplePIR
  at `r = 2, c = 2, n = 2, B = 1, w = 8, η = 1` (`8 < 256`, `setupUpload = 0`, `hint = 32`,
  `upload = 16`, `download = 16`, `IsCorrectFor 3`, total wire `≤ 128`).
* `witness_hintlessPIROfflineOnline`: concrete non-vacuity witness for zero-hint HintlessPIR at
  `r = 2, c = 2, n = 1, B = 1, w = 6, m = 1, Q = 2 ^ 20, η = 1, η_rlwe = 1` (`hLWE = 8 < 64`,
  `hQ = 8192 < 1048576`, `setupUpload = 0`, `hint = 0`, `upload = 96`, `download = 96`,
  `IsCorrectFor 3`, plus anti-smuggling `clientInit` DB-independence).
* `indexLeakingOfflineOnline_multiQueryAdvantage_eq_one` and
  `indexLeakingOfflineOnline_not_private`: negative privacy witness proving that a perfectly
  correct zero-hint scheme outputting `queryWire = encNat i.val` achieves concrete
  `multiQueryAdvantage = 1` and refutes uniform strict-PPT `IsMultiQueryCompPrivate`.
* `isCompPrivate_of_toOfflineOnline_one`: `Q = 1` converse sanity check showing `1`-query
  `IsMultiQueryCompPrivate` of `P.toOfflineOnline` recovers static `SingleServerCPIR.IsCompPrivate`.
-/

public section

namespace CslibFrontierTests.Crypto.PIROfflineOnline

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open scoped NNReal

/-! ### 1. SimplePIR Concrete Non-Vacuity Witness -/

/-- Concrete offline-hint SimplePIR instance at `r = 2, c = 2, n = 2, B = 1, w = 8, η = 1`. -/
@[expose] noncomputable def simplePIRWitness :
    OfflineOnlineCPIR (Fin 2 × Fin 2) (Fin (2 ^ 1)) :=
  simplePIROfflineOnline (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1

/-- Non-vacuity witness for `simplePIROfflineOnline`: simultaneously verifies `0` setup upload,
`32`-bit offline DB hint, `16`-bit per-query upload and download, `3`-query exact correctness,
and total `3`-query communication `≤ 128` bits. -/
theorem witness_simplePIROfflineOnline :
    simplePIRWitness.HasSetupUploadBound 0 ∧
      simplePIRWitness.HasHintBound (fun _ => 32) ∧
      simplePIRWitness.HasUploadBound 3 (fun _ => 16) ∧
      simplePIRWitness.HasDownloadBound 3 (fun _ => 16) ∧
      simplePIRWitness.IsCorrectFor 3 ∧
      ∀ κ D is tr, tr ∈ (ProbComp.eval (simplePIRWitness.runTrace κ D 3 is)).support →
        tr.totalComm ≤ 128 := by
  have hsetup : simplePIRWitness.HasSetupUploadBound 0 :=
    hasSetupUploadBound_simplePIROfflineOnline _ _ _ 2 2 1
  have hhint : simplePIRWitness.HasHintBound (fun _ => 32) := by
    simpa [simplePIRWitness] using hasHintBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1
  have hup : simplePIRWitness.HasUploadBound 3 (fun _ => 16) := by
    simpa [simplePIRWitness] using hasUploadBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1 3
  have hdown : simplePIRWitness.HasDownloadBound 3 (fun _ => 16) := by
    simpa [simplePIRWitness] using hasDownloadBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1 3
  have hcorr : simplePIRWitness.IsCorrectFor 3 :=
    isCorrect_simplePIROfflineOnline (fun _ => by norm_num) 3
  refine ⟨hsetup, hhint, hup, hdown, hcorr, fun κ D is tr htr => ?_⟩
  have htot := OfflineOnlineCPIR.totalComm_le_of_bounds hsetup hhint hup hdown κ D is tr htr
  simpa using htot

/-! ### 2. HintlessPIR Concrete Non-Vacuity Witness -/

/-- Concrete HintlessPIR parameter witness:
`r = 2, c = 2, n = 1, B = 1, w = 6, m = 1, Q = 2 ^ 20`. -/
@[expose] def hintlessWitnessParams : HintlessPIRParams where
  r := 2
  c := 2
  n := 1
  B := 1
  w := 6
  m := 1
  Q := 2 ^ 20

instance : NeZero hintlessWitnessParams.Q :=
  ⟨by norm_num [hintlessWitnessParams]⟩

/-- Concrete zero-hint HintlessPIR instance at `hintlessWitnessParams` with `η = 1, η_rlwe = 1`. -/
@[expose] noncomputable def hintlessPIRWitness :
    OfflineOnlineCPIR (Fin 2 × Fin 2) (Fin (2 ^ 1)) :=
  hintlessPIROfflineOnline hintlessWitnessParams 1 1

/-- Exact fixed-width wire bit counts for `hintlessWitnessParams` (`up = 96`, `down = 96`). -/
theorem hintlessWitnessParams_comm_bits :
    hintlessUploadBits hintlessWitnessParams = 96 ∧
      hintlessDownloadBits hintlessWitnessParams = 96 := by
  have hQsize : Nat.size (2 ^ 20) = 21 := by decide
  constructor <;>
    simp only [hintlessUploadBits, hintlessDownloadBits, hintlessWitnessParams,
      HintlessPIRParams.d, HintlessPIRParams.numBlocks, hQsize] <;>
    norm_num

/-- Non-vacuity witness for `hintlessPIROfflineOnline`: simultaneously verifies `0` setup upload,
`0` offline DB hint, `96`-bit per-query upload and download, `3`-query exact correctness, and
anti-smuggling database-independence of `clientInit`. -/
theorem witness_hintlessPIROfflineOnline :
    hintlessPIRWitness.HasSetupUploadBound 0 ∧
      hintlessPIRWitness.HasHintBound 0 ∧
      hintlessPIRWitness.HasUploadBound 3 (fun _ => 96) ∧
      hintlessPIRWitness.HasDownloadBound 3 (fun _ => 96) ∧
      hintlessPIRWitness.IsCorrectFor 3 ∧
      ∀ κ D crs cst0 setupWire sst0 hintWire,
        crs ∈ (ProbComp.eval (hintlessPIRWitness.sampleCRS κ)).support →
        (cst0, setupWire) ∈ (ProbComp.eval (hintlessPIRWitness.clientSetup κ crs)).support →
        (sst0, hintWire) ∈
          (ProbComp.eval (hintlessPIRWitness.serverPreprocess κ D crs setupWire)).support →
        hintlessPIRWitness.clientInit κ cst0 crs hintWire =
          hintlessPIRWitness.clientInit κ cst0 crs [] := by
  have hsetup : hintlessPIRWitness.HasSetupUploadBound 0 :=
    hasSetupUploadBound_hintlessPIROfflineOnline hintlessWitnessParams 1 1
  have hhint : hintlessPIRWitness.HasHintBound 0 :=
    hasHintBound_hintlessPIROfflineOnline hintlessWitnessParams 1 1
  have hup : hintlessPIRWitness.HasUploadBound 3 (fun _ => 96) :=
    hintlessWitnessParams_comm_bits.1 ▸
      hasUploadBound_hintlessPIROfflineOnline hintlessWitnessParams 1 1 3
  have hdown : hintlessPIRWitness.HasDownloadBound 3 (fun _ => 96) :=
    hintlessWitnessParams_comm_bits.2 ▸
      hasDownloadBound_hintlessPIROfflineOnline hintlessWitnessParams 1 1 3
  have hcorr : hintlessPIRWitness.IsCorrectFor 3 := by
    refine isCorrect_hintlessPIROfflineOnline hintlessWitnessParams 1 1 ?_ ?_ ?_ 3
    · norm_num [hintlessWitnessParams]
    · norm_num [hintlessWitnessParams, HintlessPIRParams.q]
    · norm_num [hintlessWitnessParams, HintlessPIRParams.q, HintlessPIRParams.d]
  refine ⟨hsetup, hhint, hup, hdown, hcorr, fun κ D crs cst0 setupWire sst0 hintWire h1 h2 h3 => ?_⟩
  exact OfflineOnlineCPIR.clientInit_db_indep_of_hintBound_zero hhint h1 h2 h3

/-! ### 3. Negative Privacy Witness (`indexLeakingOfflineOnline`) -/

/-- Trivially insecure zero-hint `OfflineOnlineCPIR` scheme that sends `encNat i.val` in the clear
as `queryWire` and answers with `[D i]`. Used to witness non-vacuity of `multiQueryAdvantage` and
`IsMultiQueryCompPrivate`. -/
@[expose] def indexLeakingOfflineOnline : OfflineOnlineCPIR (Fin 2) Bool where
  CRS _ := Unit
  ClientSetupState _ := Unit
  ServerState _ := Unit
  ClientState _ := Unit
  QueryState _ := Unit
  sampleCRS _ := pure ()
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ _ _ _ := pure ((), [])
  clientInit _ _ _ _ := ()
  query _ _ i := pure ((), (), encNat i.val)
  answer _ D _ qWord :=
    ((), [D ⟨(Decoder.nat.decode qWord) % 2, Nat.mod_lt _ (by decide)⟩])
  reconstruct _ _ _ _ aWord := aWord.headD false

/-- `indexLeakingOfflineOnline` is perfectly correct for every query count `Q`. -/
theorem isCorrect_indexLeakingOfflineOnline : indexLeakingOfflineOnline.IsCorrect := by
  intro Q
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  have hloop : ∀ k (hk : k ≤ Q) (st : LoopState indexLeakingOfflineOnline κ k),
      st ∈ (ProbComp.eval (indexLeakingOfflineOnline.runAdaptiveLoop κ D () [] () ()
        (.ofStatic is) k hk)).support →
      st.outputs = fun j => D (is ⟨j.val, by omega⟩) := by
    intro k hk st hst
    induction k with
    | zero =>
      funext j
      exact Fin.elim0 j
    | succ k ih =>
      simp only [OfflineOnlineCPIR.runAdaptiveLoop, indexLeakingOfflineOnline,
        AdaptiveQueryStrategy.ofStatic] at hst
      supp_cases hst with ⟨prev, hprev, rfl⟩
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hmod : (is ⟨k, hk⟩).val % 2 = (is ⟨k, hk⟩).val :=
          Nat.mod_eq_of_lt (is ⟨k, hk⟩).isLt
        simp only [Fin.snoc_last, List.headD_cons, Decoder.decode_enc, hmod, Fin.eta, Fin.val_last]
      · simpa [Fin.snoc_castSucc] using congrFun (ih (Nat.le_of_succ_le hk) prev hprev) j'
  simp only [indexLeakingOfflineOnline] at htr
  supp_cases htr with ⟨u, st, hst, rfl⟩
  cases u
  exact hloop Q le_rfl st hst

/-- Concrete negative privacy witness: `indexLeakingOfflineOnline` has `multiQueryAdvantage = 1`
between constant strategies `0` and `1` at `Q = 1`. -/
theorem indexLeakingOfflineOnline_multiQueryAdvantage_eq_one (κ : ℕ) (D : Fin 2 → Bool) :
    indexLeakingOfflineOnline.multiQueryAdvantage κ D 1
        (.ofStatic fun _ => 0) (.ofStatic fun _ => 1)
        (fun v => pure (decide (v.2.2 0 = encNat 1))) = 1 := by
  have h0 : (ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
      (.ofStatic fun _ => 0))).bind (fun v => ProbComp.eval (pure (decide (v.2.2 0 = encNat 1)))) =
      PMF.pure false := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [indexLeakingOfflineOnline, OfflineOnlineCPIR.runQueryLoop,
      AdaptiveQueryStrategy.ofStatic, pmf_norm]
    congr 1
  have h1 : (ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
      (.ofStatic fun _ => 1))).bind (fun v => ProbComp.eval (pure (decide (v.2.2 0 = encNat 1)))) =
      PMF.pure true := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [indexLeakingOfflineOnline, OfflineOnlineCPIR.runQueryLoop,
      AdaptiveQueryStrategy.ofStatic, pmf_norm]
    congr 1
  rw [OfflineOnlineCPIR.multiQueryAdvantage, h0, h1]
  apply NNReal.coe_injective
  simp [Game.succProbability]

/-- Index encoding for `Fin 2` via `encNat`. -/
@[expose] def encFin2 : Fin 2 ↪ List Bool :=
  ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

/-- Asymptotic negative privacy witness: `indexLeakingOfflineOnline` is NOT
`IsMultiQueryCompPrivate` (a uniform strict-PPT word-level distinguisher achieves constant
advantage `1`). -/
theorem indexLeakingOfflineOnline_not_private (D : Fin 2 → Bool) :
    ¬ indexLeakingOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encFin2 D 1 := by
  intro hPriv
  let dec := Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  let Adv : Crypto.Distinguisher := fun _ w =>
    pure (decide ((dec.decode w).2.2.headD [] = encNat 1))
  have hdec := dec.computableInPolyTime
  have hAdv : IsPPT encBool Adv := by
    dsimp only [Adv]
    have hf : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide ((dec.decode p.2).2.2.headD [] = encNat 1))
        (encProd encUnary encBits) encBool := by
      realize_ppt
    exact hf.isPPTOn
  have hneg := hPriv (fun _ => .ofStatic fun _ => 0) (fun _ => .ofStatic fun _ => 1)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _) Adv hAdv
  have h0 (κ : ℕ) : distinguishingGame
      ((ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
        (.ofStatic fun _ => 0))).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) =
      PMF.pure false := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv, dec, indexLeakingOfflineOnline,
      OfflineOnlineCPIR.runQueryLoop, OfflineOnlineCPIR.encodeMultiQueryServerView,
      OfflineOnlineCPIR.encServerViewWords, AdaptiveQueryStrategy.ofStatic, pmf_norm, ofFn_snoc,
      List.ofFn_zero, List.nil_append, Decoder.decode_enc, List.headD_cons]
    congr 1
  have h1 (κ : ℕ) : distinguishingGame
      ((ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
        (.ofStatic fun _ => 1))).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) =
      PMF.pure true := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv, dec, indexLeakingOfflineOnline,
      OfflineOnlineCPIR.runQueryLoop, OfflineOnlineCPIR.encodeMultiQueryServerView,
      OfflineOnlineCPIR.encServerViewWords, AdaptiveQueryStrategy.ofStatic, pmf_norm, ofFn_snoc,
      List.ofFn_zero, List.nil_append, Decoder.decode_enc, List.headD_cons]
    congr 1
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_
  refine hneg.congr fun κ => ?_
  dsimp only
  rw [h0 κ, h1 κ]
  apply NNReal.coe_injective
  simp [Game.succProbability]

/-! ### 4. `Q = 1` Converse Compatibility Sanity Check -/

/-- Converse sanity check: `1`-query `IsMultiQueryCompPrivate` of `P.toOfflineOnline` recovers
static pairwise `SingleServerCPIR.IsCompPrivate` for `P`. -/
theorem isCompPrivate_of_toOfflineOnline_one {ι β : Type} {P : SingleServerCPIR ι β}
    {encIdx : ι ↪ List Bool} {D : ι → β}
    (hPriv : P.toOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encIdx D 1) :
    P.IsCompPrivate := by
  intro i₀ i₁ Adv hAdv
  have h1 := hPriv (fun _ => .ofStatic fun _ => i₀) (fun _ => .ofStatic fun _ => i₁)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
  let dec := Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits))
  let Adv' : Crypto.Distinguisher := fun κ w => Adv κ ((dec.decode w).2.2.headD [])
  have hdec := dec.computableInPolyTime
  have hAdv' : IsPPT encBool Adv' := by
    dsimp only [Adv']
    have hprep : ComputableInPolyTime
        (fun x : ℕ × List Bool => (x.1, (dec.decode x.2).2.2.headD []))
        (encProd encUnary encBits) (encProd encUnary encBits) := by
      realize_ppt
    exact hAdv.on.preprocess hprep
  have hEq (i : ι) (κ : ℕ) :
      distinguishingGame
          ((ProbComp.eval (P.toOfflineOnline.multiQueryServerView κ D 1
            (.ofStatic fun _ => i))).map
            (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv' κ) =
        distinguishingGame (ProbComp.eval (P.serverQuery κ i)) (Adv κ) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv', dec, OfflineOnlineCPIR.runQueryLoop,
      SingleServerCPIR.toOfflineOnline, SingleServerCPIR.serverQuery_eq,
      OfflineOnlineCPIR.encodeMultiQueryServerView, OfflineOnlineCPIR.encServerViewWords,
      AdaptiveQueryStrategy.ofStatic, pmf_norm, ofFn_snoc, List.ofFn_zero, List.nil_append,
      Decoder.decode_enc, List.headD_cons]
  simpa only [hEq i₀, hEq i₁] using h1 Adv' hAdv'

end CslibFrontierTests.Crypto.PIROfflineOnline
