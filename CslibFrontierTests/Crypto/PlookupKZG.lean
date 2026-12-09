/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Plookup.KZG
import CslibFrontierTests.Crypto.KZG
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Concrete Witnesses for KZG-Compiled Plookup and `q`-SDH Transcript Binding

External-module non-vacuity tests for `CslibFrontier.Crypto.Protocols.Plookup.KZG` using
`CslibFrontierTests.Crypto.KZG.testPairing` at prime `p = 7` (`d = 1`, `ω = 2` primitive 3rd root
of unity, SRS degree `4`, trapdoor `τ = 3`):

1. **Completeness, forged-opening extraction, strict-PPT reduction, and zero-loss bound**: jointly
   exercises `plookupKZG_complete`, `plookupKZG_extractTrapdoor_of_forgedEval` (concrete forged
   opening on `p = 0` at `z = 0`), `isPPT_plookupTranscriptToQSDH`, and
   `succProbability_plookupKZGTranscriptBindGame_le_qsdhGame`.
2. **Nontrivial winning transcript-binding break**: two verifying ten-slot transcripts against zero
   commitments that disagree on slot `f(0)` (`0 ≠ 1`), confirming
   `plookupTranscriptExtractQSDH_sound` extracts `(0, 3⁻¹ • g₀)`.
3. **Soundness dichotomy on invalid `Z = 0`**: instantiates `plookupKZG_soundness_dichotomy`
   alongside the invalid `Z(1) = 0 ≠ 1` witness.
-/

set_option linter.privateModule false

open Polynomial Finset Cslib Cslib.Crypto Cslib.Crypto.BonehBoyenSig
open Cslib.Crypto.Protocols.KZG Cslib.Crypto.Protocols.Plookup
open Cslib.Probability Turing.MultiTapeTM
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.KZG

private abbrev p7 : PrimeDesc := ⟨7, by decide⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem kzgVerifySingle_zero_forge_p7 :
    kzgVerifySingle (KZGSRS.setup testPairing p7 4 (3 : ZMod 7))
      (0 : ZMod 7) (0 : ZMod 7) (1 : ZMod 7) (-(3 : ZMod 7)⁻¹) = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [KZGSRS.setup, zero_sub, zero_smul, sub_zero, one_smul]
  have h1 : testPairing.pair p7 (-(1 : ZMod 7)) (testPairing.G₁.generator p7) =
      (-1 : ZMod 7) • testPairing.GT.generator p7 := by
    simpa only [neg_one_smul, one_smul, mul_one] using
      testPairing.pair_smul_generator_smul_generator (d := p7) (-1 : ZMod 7) (1 : ZMod 7)
  have h2 : testPairing.pair p7 (-(3 : ZMod 7)⁻¹) ((3 : ZMod 7) • testPairing.G₁.generator p7) =
      (-(3 : ZMod 7)⁻¹ * 3) • testPairing.GT.generator p7 := by
    simpa only [smul_eq_mul, mul_one] using
      testPairing.pair_smul_generator_smul_generator (d := p7) (-(3 : ZMod 7)⁻¹) (3 : ZMod 7)
  have h3 : (-(3 : ZMod 7)⁻¹ * 3 : ZMod 7) = -1 := by
    rw [neg_mul, inv_mul_cancel₀ (by decide)]
  change testPairing.pair p7 (-(1 : ZMod 7)) (testPairing.G₁.generator p7) =
    testPairing.pair p7 (-(3 : ZMod 7)⁻¹) ((3 : ZMod 7) • testPairing.G₁.generator p7)
  rw [h1, h2, h3]

/-- Joint concrete witness over `testPairing` at `p = 7`, `τ = 3`: exercises `plookupKZG_complete`,
`plookupKZG_extractTrapdoor_of_forgedEval`, `isPPT_plookupTranscriptToQSDH`, and
`succProbability_plookupKZGTranscriptBindGame_le_qsdhGame`. -/
example :
    let srs := KZGSRS.setup testPairing p7 4 (3 : ZMod 7)
    let t : Fin 3 → ZMod 7 := ![1, 3, 5]
    let f : Fin 2 → ZMod 7 := ![3, 1]
    let setup : ℕ → PMF testPairing.G₀.Desc := fun _ => PMF.pure p7
    let deg : ℕ → ℕ := fun _ => 4
    let s0 : PlookupSlotWord := ⟨0, []⟩
    let o0 : PlookupOpenWords := ⟨s0, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩
    let c0 : PlookupCommitments (List Bool) := ⟨[], [], [], [], [], []⟩
    let A : PlookupKZGTranscriptBindAdversary testPairing :=
      fun _ _ => pure ⟨c0, 2, 0, o0, o0⟩
    (∃ s : Fin 5 → ZMod 7,
      ∀ β γ v ζ : ZMod 7,
        (∀ k : Fin 2, plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
        let fPoly := plookupInterp 1 (2 : ZMod 7) (Fin.snoc f 0)
        let tPoly := plookupInterp 1 (2 : ZMod 7) t
        let h₁Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₁ s)
        let h₂Poly := plookupInterp 1 (2 : ZMod 7) (plookupSplitH₂ s)
        let zPoly := plookupInterp 1 (2 : ZMod 7)
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
        let qPoly := plookupQuotPoly 1 (2 : ZMod 7) β γ v fPoly tPoly h₁Poly h₂Poly zPoly
        plookupKZGVerify srs 1 2 β γ v ζ
          (plookupKZGCommit srs fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGEvals (2 : ZMod 7) ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly)
          (plookupKZGOpen srs 2 ζ fPoly tPoly h₁Poly h₂Poly zPoly qPoly) = true) ∧
      (let w := kzgExtractTrapdoor (P := testPairing) (desc := p7)
          (1 : ZMod 7) (-(3 : ZMod 7)⁻¹) ((0 : Polynomial (ZMod 7)).eval 0)
          (kzgOpenSingle srs (0 : Polynomial (ZMod 7)) 0).proof;
        (3 : ZMod 7) ≠ 0 ∧ w = ((3 : ZMod 7) - 0)⁻¹ • testPairing.G₀.generator p7 ∧
          testPairing.pair p7 w (srs.g1Tau - (0 : ZMod 7) • testPairing.G₁.generator p7) =
            testPairing.GT.generator p7) ∧
      (plookupTranscriptToQSDH testPairing A).IsPPT ∧
      ∀ n, Game.succProbability (plookupKZGTranscriptBindGame testPairing deg setup A n) ≤
        Game.succProbability
          (qsdhGame testPairing deg setup (plookupTranscriptToQSDH testPairing A) n) := by
  intro srs t f setup deg s0 o0 c0 A
  have hω : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hforge : kzgVerifySingle srs (kzgCommit srs (0 : Polynomial (ZMod 7)))
      (0 : ZMod 7) (1 : ZMod 7) (-(3 : ZMod 7)⁻¹) = true := by
    rw [kzgCommit_zero]
    exact kzgVerifySingle_zero_forge_p7
  have hA : A.IsPPT :=
    (ComputableInPolyTime.const (⟨c0, 2, 0, o0, o0⟩ : PlookupTranscriptBreak)).isPPTOn
  exact ⟨plookupKZG_complete (P := testPairing) (desc := p7) (tSrs := 4) (3 : ZMod 7) hω
      (by omega) hf,
    plookupKZG_extractTrapdoor_of_forgedEval (P := testPairing) (desc := p7) (tSrs := 4)
      (3 : ZMod 7) (by simp) (by simp) hforge,
    isPPT_plookupTranscriptToQSDH testPairing hA,
    succProbability_plookupKZGTranscriptBindGame_le_qsdhGame testPairing deg setup A⟩

/-- Nontrivial winning Plookup KZG transcript-binding witness over `testPairing` at `p = 7`,
`τ = 3`: two verifying ten-slot transcripts for zero commitments disagree on slot `f(0)` (`0 ≠ 1`),
and `plookupTranscriptExtractQSDH` extracts a verified `q`-SDH witness `(0, encode (3⁻¹ • 1))`. -/
example :
    ∃ out : PlookupTranscriptBreak,
      IsEncodedPlookupKZGTranscriptBreak testPairing p7 4 (3 : ZMod 7) out ∧
        let res := plookupTranscriptExtractQSDH testPairing p7 out
        (3 : ZMod 7) + (res.1 : ZMod 7) ≠ 0 ∧
          res.2 = testPairing.G₀.encode p7
            (((3 : ZMod 7) + (res.1 : ZMod 7))⁻¹ • testPairing.G₀.generator p7) := by
  let enc0 : List Bool := testPairing.G₀.encode p7 (0 : ZMod 7)
  let s0 : PlookupSlotWord := ⟨0, enc0⟩
  let s1 : PlookupSlotWord := ⟨1, testPairing.G₀.encode p7 (-(3 : ZMod 7)⁻¹)⟩
  let o1 : PlookupOpenWords := ⟨s0, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩
  let o2 : PlookupOpenWords := ⟨s1, s0, s0, s0, s0, s0, s0, s0, s0, s0⟩
  let out : PlookupTranscriptBreak := ⟨⟨enc0, enc0, enc0, enc0, enc0, enc0⟩, 2, 0, o1, o2⟩
  have hslot0 : ∀ z : ZMod 7, IsValidEncodedKZGSlot testPairing p7 4 (3 : ZMod 7) enc0 z s0 :=
    fun z => ⟨0, 0, rfl, rfl, by simp [kzgVerifySingle, s0]⟩
  have hslot1 : IsValidEncodedKZGSlot testPairing p7 4 (3 : ZMod 7) enc0 (0 : ZMod 7) s1 :=
    ⟨0, -(3 : ZMod 7)⁻¹, rfl, rfl, by simpa [s1] using kzgVerifySingle_zero_forge_p7⟩
  have hbreak : IsEncodedPlookupKZGTranscriptBreak testPairing p7 4 (3 : ZMod 7) out :=
    ⟨⟨hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      ⟨hslot1, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _, hslot0 _,
        hslot0 _⟩,
      Or.inl (by decide)⟩
  exact ⟨out, hbreak, plookupTranscriptExtractQSDH_sound testPairing p7 4 (3 : ZMod 7) hbreak⟩

/-- Concrete soundness dichotomy witness over `testPairing` at `p = 7`, `τ = 3`, exercising
`plookupKZG_soundness_dichotomy` on the invalid all-zero polynomial tuple (`Z(1) = 0 ≠ 1`). -/
example :
    let srs := KZGSRS.setup testPairing p7 4 (3 : ZMod 7)
    ∀ evals opens,
      plookupKZGVerify srs 1 2 0 0 0 4
        (plookupKZGCommit srs (0 : Polynomial (ZMod 7)) 0 0 0 0 0) evals opens = true →
      (plookupAggPoly 1 (2 : ZMod 7) 0 0 0 0 0 0 0 0).eval 4 =
          (0 : Polynomial (ZMod 7)).eval 4 * ((4 : ZMod 7) ^ 3 - 1) ∨
        ∃ (z : ZMod 7) (w : ZMod 7),
          (3 : ZMod 7) ≠ z ∧ w = ((3 : ZMod 7) - z)⁻¹ • testPairing.G₀.generator p7 ∧
            testPairing.pair p7 w (srs.g1Tau - z • testPairing.G₁.generator p7) =
              testPairing.GT.generator p7 :=
  fun _ _ hv =>
    plookupKZG_soundness_dichotomy (P := testPairing) (desc := p7) (tSrs := 4) (3 : ZMod 7)
      1 2 0 0 0 4 (by simp [natDegree_zero]) (by simp [natDegree_zero])
      (by simp [natDegree_zero]) (by simp [natDegree_zero])
      (by simp [natDegree_zero]) (by simp [natDegree_zero]) hv
