/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.ReInsPIRe
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.EpochPIR
public import CslibFrontierTests.Crypto.PIROfflineOnline
import Mathlib.Tactic.NormNum

/-!
# Joint 4-Scheme Non-Vacuity Witness for the Lattice `OfflineOnlineCPIR` Instantiations

External-module client tests for the Layer 2 lattice instantiations of the unified
`OfflineOnlineCPIR` interface (tracked under `#12909`), certifying concrete wire bounds and exact
correctness for **all four** schemes simultaneously against the same `OfflineOnlineCPIR` record:

* **SimplePIR** (`simplePIRWitness`, Layer 1): `0` setup upload, `32`-bit hint, `16`-bit upload and
  download, `IsCorrectFor 3`.
* **HintlessPIR** (`hintlessPIRWitness`, Layer 1): `0` setup upload, `0` hint, `96`-bit upload and
  download, `IsCorrectFor 3`.
* **ReInsPIRe** (`reinspireLatticeWitness`): `d = 4, q = 65537, p = 2, bDec = 6, ℓ = 3,
  qA = 65537, qB = 1024`, uniform secrets, `ηKsk = ηE = 1`, `N = 3, W = 2` (noise budget
  `36430 < 65537`): `0` setup upload, `0` hint, exact upload/download bits, `IsCorrectFor 3`.
* **EpochPIR** (`epochLatticeWitness`): `d = d' = 2, B = 2, Q = 33, q = 32, r = 1, p = 2` with
  `cmuxRowSelector` (row noise budget `22 < 33`): once-per-epoch setup upload, `0` hint, exact
  upload/download bits, full-epoch `IsCorrectFor 2`.
-/

public section

namespace CslibFrontierTests.Crypto.PIROfflineOnlineLattice

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion Cslib.Probability
open Cslib.Crypto.Protocols.PIR.Computational
open CslibFrontierTests.Crypto.PIROfflineOnline

/-! ### 1. ReInsPIRe Witness -/

/-- Concrete constant-parameter ReInsPIRe family (`d = 4, q = 65537, p = 2`, uniform secrets,
`qA = q`, `qB = 1024`, `ηKsk = ηE = 1`). -/
@[expose] def reinspireLatticeFamily : ReInsPIReFamily where
  m := fun _ => 2
  q := fun _ => 65537
  p := 2
  bDec := fun _ => 6
  ℓ := fun _ => 3
  qA := fun _ => 65537
  qB := fun _ => 1024
  ηS := none
  ηKsk := fun _ => 1
  ηE := fun _ => 1

instance (κ : ℕ) : NeZero (reinspireLatticeFamily.q κ) := ⟨by simp [reinspireLatticeFamily]⟩

/-- `reinspireLatticeFamily.ValidMargin 3 2` (noise budget `36430 < 65537`). -/
theorem reinspireLatticeFamily_validMargin : reinspireLatticeFamily.ValidMargin 3 2 := by
  have hms : asymModSwitchNoiseBound 65537 65537 1024 4 32768 = 32 := by decide
  have hpk : InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide
  intro κ
  refine ⟨⟨by dsimp [reinspireLatticeFamily]; norm_num, ⟨32768, rfl⟩,
    by dsimp [reinspireLatticeFamily]; norm_num, by dsimp [reinspireLatticeFamily]; norm_num,
    by dsimp [reinspireLatticeFamily]; norm_num, by dsimp [reinspireLatticeFamily]; norm_num,
    by dsimp [reinspireLatticeFamily]; norm_num⟩, ?_⟩
  dsimp only [reinspireLatticeFamily, ReInsPIReFamily.secretBound, ReInsPIReFamily.d]
  norm_num [hms, hpk]

/-- Concrete zero-hint ReInsPIRe instance at `reinspireLatticeFamily` with `N = 3`, `W = 2`. -/
@[expose] noncomputable def reinspireLatticeWitness :
    OfflineOnlineCPIR (Fin 3) (Fin 2 → ZMod reinspireLatticeFamily.p) :=
  reinspireOfflineOnline reinspireLatticeFamily 3 2

/-- Non-vacuity witness for `reinspireOfflineOnline`: `0` setup upload, `0` hint, exact per-query
upload and download bits, and `3`-query exact correctness. -/
theorem witness_reinspireOfflineOnline :
    reinspireLatticeWitness.HasSetupUploadBound 0 ∧
      reinspireLatticeWitness.HasHintBound 0 ∧
      reinspireLatticeWitness.HasUploadBound 3 (reinspireUploadBits reinspireLatticeFamily 3) ∧
      reinspireLatticeWitness.HasDownloadBound 3 (reinspireDownloadBits reinspireLatticeFamily 2) ∧
      reinspireLatticeWitness.IsCorrectFor 3 :=
  ⟨hasSetupUploadBound_reinspireOfflineOnline _ 3 2, hasHintBound_reinspireOfflineOnline _ 3 2,
    hasUploadBound_reinspireOfflineOnline _ 3 2 3, hasDownloadBound_reinspireOfflineOnline _ 3 2 3,
    isCorrect_reinspireOfflineOnline _ 3 2 reinspireLatticeFamily_validMargin 3⟩

/-- Closed-form wire bits of the ReInsPIRe witness (`48 * clog 2 q + 3 * clog 2 q` upload,
`4 * (clog 2 qA + clog 2 qB)` download). -/
theorem reinspireLatticeWitness_bits (κ : ℕ) :
    reinspireUploadBits reinspireLatticeFamily 3 κ = 51 * Nat.clog 2 65537 ∧
      reinspireDownloadBits reinspireLatticeFamily 2 κ =
        4 * (Nat.clog 2 65537 + Nat.clog 2 1024) := by
  constructor
  · simp only [reinspireUploadBits, reinspireLatticeFamily]
    ring
  · simp only [reinspireDownloadBits, reinspireLatticeFamily]
    norm_num

/-! ### 2. EpochPIR Witness -/

/-- Zero-noise coefficient-expansion key (`0` masks) under secret `z`. -/
@[expose] def epochWitnessKsk (z : Negacyclic (ZMod 33) (2 ^ 1)) : ExpandKey 1 1 33 1 where
  keys r := ⟨fun j => ⟨0, (2 ^ (j.val * 6) : ZMod 33) • stepAutomorph (le_refl 1) r z⟩⟩

/-- Zero-noise packed-secret ciphertext (`0` mask) encrypting the padded secret of `s`. -/
@[expose] def epochWitnessCt (s : Negacyclic (ZMod 32) (2 ^ 1)) : Ciphertext (2 ^ 1) 33 :=
  ⟨0, queryScale (32 / 2 ^ 1) 33 1 •
    castPoly (q := 33) (BFV.plainLift (epochPadSecret 1 1 (32 / 2 ^ 1) s))⟩

/-- Concrete EpochPIR scheme: `d = d' = 2`, `B = 2`, `Q = 33`, `q = 32`, `r = 1`, `p = 2`, with
`cmuxRowSelector`, secret `[1, 0]`, and zero column errors. -/
noncomputable abbrev epochLatticeScheme : EpochPIRScheme where
  m := 1
  m' := 1
  v := 1
  Q := 33
  q := 32
  r := 1
  p := 2
  bDec := 6
  ℓ := 1
  hm := le_refl 1
  Row := cmuxRowSelector 1 1 33 2 6 1 33 33 (pure 0) (pure 0)
  codec := cmuxRowSelectorWireCodec 1 1 33 2 6 1 33 33 (pure 0) (pure 0)
  secretSamp := pure (Negacyclic.ofCoeffs ![1, 0])
  errSamp := pure 0
  kskAndCtSamp z s := pure (epochWitnessKsk z, epochWitnessCt s)

/-- Concrete stateful EpochPIR `OfflineOnlineCPIR` instance. -/
@[expose] noncomputable def epochLatticeWitness :
    OfflineOnlineCPIR (Fin (2 ^ 1) × Fin (2 ^ 1) × Fin (2 ^ 1)) (ZMod 2) :=
  epochLatticeScheme.toOfflineOnline

/-- `epochLatticeScheme` satisfies the EpochPIR correctness hypotheses with `B_s = 1`,
`B_ksk = B_0 = B_e = 0`, and row tolerance `B_in = 5`. -/
theorem epochLatticeScheme_correctParams :
    epochLatticeScheme.CorrectParams 1 0 0
      (2 ^ epochLatticeScheme.m * (epochLatticeScheme.p - 1) * 0) 5 where
  Q_odd := by decide
  Q_dec := by decide
  r_dvd := by decide
  p_two := by decide
  p_dvd := by decide
  Q_rem := by decide
  s_lt := by decide
  row := cmuxRowSelector_correct 1 1 33 2 6 1 33 33 0 0 5 (by decide) (by decide) (by decide)
    (pure 0) (pure 0)
    (fun z hz i => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hz
      simp [hz])
    (fun e he i => by
      simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at he
      simp [he])
    (by decide)
  secret s hs j := by
    simp only [epochLatticeScheme, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hs
    subst hs
    revert j
    decide
  ksk z s x hx := by
    simp only [epochLatticeScheme, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨fun r => ⟨fun _ => 0, fun j => ?_, fun _ _ => by simp⟩, 0, ?_, fun _ => by simp⟩
    · simp only [epochWitnessKsk, Ciphertext.phase, map_zero, add_zero, epochLatticeScheme]
      ring
    · simp only [epochWitnessCt, Ciphertext.phase, map_zero, add_zero, epochLatticeScheme]
      ring
  eta_le := by decide
  noise_le := by decide

/-- Non-vacuity witness for the stateful EpochPIR instantiation: exact once-per-epoch setup upload,
`0` hint, exact per-query upload and download bits over the full epoch, and full-epoch exact
correctness `IsCorrectFor (2 ^ 1)`. -/
theorem witness_epochPIROfflineOnline :
    epochLatticeWitness.HasSetupUploadBound (fun _ => epochLatticeScheme.epochSetupUploadBits) ∧
      epochLatticeWitness.HasHintBound 0 ∧
      epochLatticeWitness.HasUploadBound (2 ^ 1) (fun _ => epochLatticeScheme.epochUploadBits) ∧
      epochLatticeWitness.HasDownloadBound (2 ^ 1)
        (fun _ => epochLatticeScheme.epochDownloadBits) ∧
      epochLatticeWitness.IsCorrectFor (2 ^ 1) :=
  ⟨epochLatticeScheme.hasSetupUploadBound, epochLatticeScheme.hasHintBound,
    epochLatticeScheme.hasUploadBound _, epochLatticeScheme.hasDownloadBound _,
    epochLatticeScheme.isCorrectFor_epoch epochLatticeScheme_correctParams fun E hE t k => by
      simp only [epochLatticeScheme, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hE
      simp [hE]⟩

/-- Closed-form wire bits of the EpochPIR witness (`8 * clog 2 33` setup upload,
`2 * clog 2 32 + 16 * clog 2 33` upload, `4 * clog 2 33` download). -/
theorem epochLatticeScheme_bits :
    epochLatticeScheme.epochSetupUploadBits = 8 * Nat.clog 2 33 ∧
      epochLatticeScheme.epochUploadBits = 2 * Nat.clog 2 32 + 16 * Nat.clog 2 33 ∧
      epochLatticeScheme.epochDownloadBits = 4 * Nat.clog 2 33 := by
  obtain ⟨hek, hq, hr⟩ := cmuxRowSelectorWireCodec_bits 1 1 33 2 6 1 33 33 (pure 0) (pure 0)
  refine ⟨?_, ?_, ?_⟩
  · change (cmuxRowSelectorWireCodec 1 1 33 2 6 1 33 33 (pure 0) (pure 0)).ek.bits +
      (1 * 1 + 1) * 2 * 2 ^ 1 * Nat.clog 2 33 = _
    rw [hek]
    ring
  · change 2 ^ 1 * Nat.clog 2 32 +
      (cmuxRowSelectorWireCodec 1 1 33 2 6 1 33 33 (pure 0) (pure 0)).query.bits = _
    rw [hq]
    ring
  · change (cmuxRowSelectorWireCodec 1 1 33 2 6 1 33 33 (pure 0) (pure 0)).resp.bits = _
    rw [hr]
    ring

/-! ### 3. Joint 4-Scheme Witness -/

/-- **Joint 4-scheme non-vacuity witness**: SimplePIR, HintlessPIR, ReInsPIRe, and EpochPIR all
instantiate the same `OfflineOnlineCPIR` record with concrete setup-upload, hint, upload, and
download bounds and exact multi-query correctness, simultaneously. -/
theorem witness_joint_four_schemes :
    (simplePIRWitness.HasSetupUploadBound 0 ∧ simplePIRWitness.HasHintBound (fun _ => 32) ∧
      simplePIRWitness.HasUploadBound 3 (fun _ => 16) ∧
      simplePIRWitness.HasDownloadBound 3 (fun _ => 16) ∧ simplePIRWitness.IsCorrectFor 3) ∧
    (hintlessPIRWitness.HasSetupUploadBound 0 ∧ hintlessPIRWitness.HasHintBound 0 ∧
      hintlessPIRWitness.HasUploadBound 3 (fun _ => 96) ∧
      hintlessPIRWitness.HasDownloadBound 3 (fun _ => 96) ∧ hintlessPIRWitness.IsCorrectFor 3) ∧
    (reinspireLatticeWitness.HasSetupUploadBound 0 ∧ reinspireLatticeWitness.HasHintBound 0 ∧
      reinspireLatticeWitness.HasUploadBound 3 (reinspireUploadBits reinspireLatticeFamily 3) ∧
      reinspireLatticeWitness.HasDownloadBound 3 (reinspireDownloadBits reinspireLatticeFamily 2) ∧
      reinspireLatticeWitness.IsCorrectFor 3) ∧
    (epochLatticeWitness.HasSetupUploadBound (fun _ => epochLatticeScheme.epochSetupUploadBits) ∧
      epochLatticeWitness.HasHintBound 0 ∧
      epochLatticeWitness.HasUploadBound (2 ^ 1) (fun _ => epochLatticeScheme.epochUploadBits) ∧
      epochLatticeWitness.HasDownloadBound (2 ^ 1)
        (fun _ => epochLatticeScheme.epochDownloadBits) ∧
      epochLatticeWitness.IsCorrectFor (2 ^ 1)) := by
  obtain ⟨s1, s2, s3, s4, s5, _⟩ := witness_simplePIROfflineOnline
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := witness_hintlessPIROfflineOnline
  exact ⟨⟨s1, s2, s3, s4, s5⟩, ⟨h1, h2, h3, h4, h5⟩, witness_reinspireOfflineOnline,
    witness_epochPIROfflineOnline⟩

end CslibFrontierTests.Crypto.PIROfflineOnlineLattice
