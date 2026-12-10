/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.ReInsPIRe

/-!
# Concrete Non-Vacuity Witnesses for Two-Dimensional and Verifiable ReInsPIRe

External `module` witnesses (without `import all`) for `ReInsPIRe.TwoDim`,
`ReInsPIRe.Verifiable`, and `ReInsPIRe.VerifiableSecurity`:

1. **Two-dimensional witness** (`d = 4, P = 2, N = ![2, 3], W = 2, p = 2, q = 65537, b = 6,
   ℓ = 3`): exact end-to-end decoding through a depth-1 RGSW CMux tree (`r₂* = 1`) and through
   monomial folding (`P = 2` partitions of width `W = d / P = 2`, `r₂* = 1`), all under nonzero
   KSK, query, RGSW, and modulus-switch noise.
2. **vReinsPIRe witness** (`p = 7, κ = 2, N = 4, W = 3, q = 65541`): exact completeness of the
   honest protocol and the `1 / 49` statistical soundness bound.
3. **External defining-equation and security-statement checks**.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRVReInsPIRe

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Probability
open scoped BigOperators

/-- Two-dimensional witness parameters (`d = 4, P = 2, N = ![2, 3], W = 2, p = 2, q = 65537`). -/
private def twoDimParams : ReInsPIReParams where
  m := 2; q := 65537; p := 2; bDec := 6; ℓ := 3
  qA := 4096; qB := 1024; qReq := 65537; P := 2; N := ![2, 3]; W := 2

private theorem twoDimParams_valid : twoDimParams.Valid :=
  ⟨by decide, ⟨32768, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩

private theorem twoDimParams_maxHeight : twoDimParams.maxHeight = 3 := by
  change Finset.univ.sup (![2, 3] : Fin 2 → ℕ) = 3
  decide

/-- **Two-dimensional witness**: CMux-tree folding (`k = 1`, budget
`4 * (3 + 9072 + 1512 + 64) + 2 = 42606 < 65537`) and monomial folding (same budget with one
external product) both decode exactly. -/
theorem witness_reinspire2D_d4_p2
    (D2 : Fin (2 ^ 1) → ReInsPIReDB twoDimParams) (D : ReInsPIReDB twoDimParams)
    (a : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c) → Fin 4 → ZMod 65537)
    (ksk5A kskNegA selA₀ selA₁ monoA₀ monoA₁ : Fin 3 → Negacyclic (ZMod 65537) 4)
    (idx : (c : Fin 2) → Fin ((![2, 3] : Fin 2 → ℕ) c)) :
    let prm := twoDimParams
    let s_int : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s : Negacyclic (ZMod 65537) 4 := castPoly s_int
    let e5 : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let e₀ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, 0, -1]
    let e₁ : Fin 3 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, -1, 1, 0]
    let kb : InspiRING.KeyBundle 4 65537 3 :=
      { ksk5 := ⟨fun j => ⟨ksk5A j, ksk5A j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph 5 InspiRING.odd_five s + castPoly (e5 j)⟩⟩
        kskNeg := ⟨fun j => ⟨kskNegA j, kskNegA j * s + (2 ^ (j.val * 6) : ZMod 65537) •
          galoisAutomorph (2 * 2 ^ 2 - 1) (InspiRING.odd_two_mul_two_pow_sub_one 2) s +
            castPoly (eNeg j)⟩⟩ }
    let r2Star : Fin 2 := ⟨1, by decide⟩
    let sel : Fin 1 → RGSWCiphertext 4 65537 3 := fun _ => rgswEncrypt 6 s 1 selA₀ selA₁ e₀ e₁
    let C_mono : RGSWCiphertext 4 65537 3 :=
      rgswEncrypt 6 s (negacyclicMonomial (2 * 4 - 1 * (4 / 2))) monoA₀ monoA₁ e₀ e₁
    let qry := reinspireQuery prm s kb a (fun _ _ => 1) idx
    (reinspireDecode prm s (reinspire2DAnswer prm 1 D2 a sel qry) = fun c => D2 r2Star c (idx c)) ∧
    (∀ (blk : Fin prm.numBlocks) (w : Fin prm.W),
      ZMod.modulusSwitch prm.p (((asymModRescale prm.q
        (reinspireMonoAnswer prm D a C_mono qry blk)).phase s).coeffs
          ⟨w.val, by have := w.isLt; change w.val < 2 at this; change w.val < 4; omega⟩) =
        D r2Star (idx r2Star) w) := by
  extract_lets prm s_int s e5 eNeg e₀ e₁ kb r2Star sel C_mono qry
  have hs : ∀ i : Fin 4, |s_int.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by fin_cases i <;> decide
  have he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ (1 : ℕ) := fun _ i => by fin_cases i <;> decide
  have hkb : InspiRING.IsKeyBundle (m := 2) (q := 65537) (ℓ := 3) 6 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, Ciphertext.phase]; rw [add_assoc, add_sub_cancel_left])
  have hms : asymModSwitchNoiseBound 65537 4096 1024 4 1 = 64 := by decide
  have hpk : InspiRING.packNoiseBound 2 6 3 1 = 9072 := by decide
  have hsel : ∀ lvl : Fin 1, IsRGSW 6 s (if r2Star.val.testBit lvl.val then 1 else 0) (sel lvl)
      e₀ e₁ := by
    intro lvl
    fin_cases lvl
    simp only [r2Star, sel, Fin.zero_eta, Nat.testBit_one_zero, ite_true]
    exact isRGSW_rgswEncrypt 6 s 1 selA₀ selA₁ e₀ e₁
  refine ⟨?_, ?_⟩
  · refine reinspire2D_correct prm twoDimParams_valid 1 1 1 1 1 s_int hs kb e5 eNeg hkb
      (fun _ i => by fin_cases i <;> decide) (fun _ i => by fin_cases i <;> decide) D2 a
      (fun _ _ => 1) (fun _ _ => by decide) idx r2Star sel (fun _ => e₀) (fun _ => e₁)
      hsel (fun _ => he₀) (fun _ => he₁) ?_
    rw [twoDimParams_maxHeight]
    change 2 * 2 * (3 * (2 - 1) * 1 + InspiRING.packNoiseBound 2 6 3 1 +
      1 * (2 * 3 * 4 * (2 ^ 6 - 1) * 1) + asymModSwitchNoiseBound 65537 4096 1024 4 1) +
        2 * (2 - 1) * (65537 % 2) < 65537
    rw [hms, hpk]
    decide
  · refine reinspireMono_correct prm twoDimParams_valid (by decide) (by decide) 1 1 1 1 s_int hs
      kb e5 eNeg hkb (fun _ i => by fin_cases i <;> decide)
      (fun _ i => by fin_cases i <;> decide) D a
      (fun _ _ => 1) (fun _ _ => by decide) idx r2Star C_mono e₀ e₁
      (isRGSW_rgswEncrypt 6 s _ monoA₀ monoA₁ e₀ e₁) he₀ he₁ ?_
    rw [twoDimParams_maxHeight]
    change 2 * 2 * (3 * (2 - 1) * 1 + InspiRING.packNoiseBound 2 6 3 1 +
      2 * 3 * 4 * (2 ^ 6 - 1) * 1 + asymModSwitchNoiseBound 65537 4096 1024 4 1) +
        2 * (2 - 1) * (65537 % 2) < 65537
    rw [hms, hpk]
    decide

/-- vReinsPIRe witness parameters (`p = 7, κ = 2, N = 4, W = 3, d = 4, q = 65541 = 7 * 9363`). -/
private def vParams : ReInsPIReParams where
  m := 2; q := 65541; p := 7; bDec := 2; ℓ := 10
  qA := 8192; qB := 4096; qReq := 65541; P := 3; N := fun _ => 4; W := 3

/-- **vReinsPIRe witness**: the honest protocol is complete (here `p ∣ q`, so the carry term
vanishes) and a fixed forged record passes with probability at most `1 / 49`. -/
theorem witness_vReinsPIRe_p7_k2 (a : (c : Fin 3) → Fin 4 → Fin 4 → ZMod 65541)
    (ksk5A kskNegA : Fin 10 → Negacyclic (ZMod 65541) 4)
    (y' : Fin 3 → ZMod 7) (z' : Fin 2 → Fin 3 → ZMod 7) :
    let prm := vParams
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    let D : Matrix (Fin 4) (Fin 3) (ZMod 7) := !![1, 2, 3; 4, 5, 6; 2, 0, 4; 3, 6, 1]
    let M : Matrix (Fin 2) (Fin 4) (ZMod 7) := !![2, 1, 5, 3; 6, 4, 0, 2]
    let γ : Fin 2 → ZMod 7 := ![3, 5]
    let iStar : Fin 4 := ⟨2, by decide⟩
    let s_int : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
    let s : Negacyclic (ZMod 65541) 4 := castPoly s_int
    let e5 : Fin 10 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 10 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : InspiRING.KeyBundle 4 65541 10 :=
      { ksk5 := ⟨fun j => ⟨ksk5A j, ksk5A j * s + (2 ^ (j.val * 2) : ZMod 65541) •
          galoisAutomorph 5 InspiRING.odd_five s + castPoly (e5 j)⟩⟩
        kskNeg := ⟨fun j => ⟨kskNegA j, kskNegA j * s + (2 ^ (j.val * 2) : ZMod 65541) •
          galoisAutomorph (2 * 2 ^ 2 - 1) (InspiRING.odd_two_mul_two_pow_sub_one 2) s +
            castPoly (eNeg j)⟩⟩ }
    let H := vReinsPIReDigest M D
    let qry := vReinsPIReQuery prm rfl (fun _ => rfl) s kb a (fun _ _ => 1) M γ iStar
    let yz := vReinsPIReDecode prm rfl rfl s (vReinsPIReAnswer prm (fun _ => rfl) rfl D a qry)
    (yz.1 = D iStar ∧ (∀ c : Fin 2, yz.2 c = H c + γ c • D iStar) ∧
      vReinsPIReVerify H γ yz.1 yz.2 = true) ∧
    (y' ≠ D iStar → ((PMF.uniformOfFintype (Matrix (Fin 2) (Fin 4) (ZMod 7) ×
      (Fin 2 → ZMod 7))).toOuterMeasure
        {mg | vReinsPIReVerify (vReinsPIReDigest mg.1 D) mg.2 y' z' = true}).toReal ≤ 1 / 49) := by
  extract_lets prm instP D M γ iStar s_int s e5 eNeg kb H qry yz
  have hval : prm.Valid :=
    ⟨by decide, ⟨32770, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩
  have hkb : InspiRING.IsKeyBundle (m := 2) (q := 65541) (ℓ := 10) 2 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, Ciphertext.phase]; rw [add_assoc, add_sub_cancel_left])
  have hmax : prm.maxHeight = 4 := by
    change Finset.univ.sup (fun _ : Fin 3 => 4) = 4
    decide
  have hms : asymModSwitchNoiseBound 65541 8192 4096 4 1 = 24 := by decide
  have hpk : InspiRING.packNoiseBound 2 2 10 1 = 1440 := by decide
  refine ⟨?_, fun hne => (vReinsPIRe_statistical_soundness_le D iStar y' z' hne).trans_eq
    (by norm_num)⟩
  refine vReinsPIRe_complete prm hval rfl (fun _ => rfl) rfl 1 1 1 s_int
    (fun i => by fin_cases i <;> decide) kb e5 eNeg hkb (fun _ i => by fin_cases i <;> decide)
    (fun _ i => by fin_cases i <;> decide) D a (fun _ _ => 1) (fun _ _ => by decide) M γ iStar ?_
  rw [hmax]
  change 2 * 7 * (4 * (7 - 1) * 1 + 4 * (7 - 1) ^ 2 / 7 * (65541 % 7) +
    InspiRING.packNoiseBound 2 2 10 1 + asymModSwitchNoiseBound 65541 8192 4096 4 1) +
      2 * (7 - 1) * (65541 % 7) < 65541
  rw [hms, hpk]
  decide

/-- External defining-equation check for `reinspireLinearQuery`. -/
example (prm : ReInsPIReParams) (s : Negacyclic (ZMod prm.q) prm.d)
    (kb : InspiRING.KeyBundle prm.d prm.q prm.ℓ)
    (a : (c : Fin prm.P) → Fin (prm.N c) → Fin prm.d → ZMod prm.q)
    (e : (c : Fin prm.P) → Fin (prm.N c) → ℤ)
    (v : (c : Fin prm.P) → Fin (prm.N c) → ZMod prm.p) (c : Fin prm.P) (r : Fin (prm.N c)) :
    (reinspireLinearQuery prm s kb a e v).kb = kb ∧
      (reinspireLinearQuery prm s kb a e v).bodies c r =
        a c r ⬝ᵥ s.coeffs + (e c r : ZMod prm.q) +
          (((v c r).val * prm.delta : ℕ) : ZMod prm.q) := by
  rw [reinspireLinearQuery_eq]
  exact ⟨rfl, rfl⟩

/-- The concrete computational-soundness bound specializes to `p = 7`, `κ_mac = 2`. -/
example (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] [Fact F.p.Prime] (hp : F.p = 7)
    (D : Matrix (Fin 4) (Fin 3) (ZMod F.p)) (iStar : Fin 4) (κ : ℕ)
    (A : List Bool → PMF ((Fin 3 → ZMod F.p) × (Fin 2 → Fin 3 → ZMod F.p))) :
    (Game.succProbability (vReinsPIReCheatGame D iStar
      (fun M γ => vReinsPIReClientViewAt F 4 2 M γ iStar κ) A) : ℝ) ≤
      1 / 49 + Game.advantage
        (vReinsPIReCheatGame D iStar (fun M γ => vReinsPIReClientViewAt F 4 2 M γ iStar κ) A)
        (vReinsPIReCheatGame D iStar (fun _ _ => vReinsPIReDummyView F 4 2 κ) A) := by
  have h := vReinsPIRe_computational_soundness_le F D iStar κ A
  have hpow : (1 / (F.p : ℝ)) ^ 2 = 1 / 49 := by
    rw [hp]
    norm_num
  rw [hpow] at h
  exact h

/-- External checks for the asymptotic vReinsPIRe security theorems at `N = 4, κ_mac = 2`. -/
example (F : ReInsPIReFamily) [∀ κ, NeZero (F.q κ)] [Fact F.p.Prime]
    (D : Matrix (Fin 4) (Fin 3) (ZMod F.p)) (i₀ i₁ : Fin 4) (hF : F.IsPolyTime)
    (hcirc : InspiRING.AutomorphCircularSecure F.m (fun _ => (1 + 2) * 4) F.q F.bDec F.ℓ
      (fun κ => F.secretLaw κ) (fun κ => F.kskErrorLaw κ)
      (fun κ => F.queryErrorLaw ((1 + 2) * 4) κ))
    (hlwe : DecisionModuleLWEWith (fun _ => (1 + 2) * 4) (fun _ => 1)
      (fun κ => 2 ^ F.m κ) F.q (fun κ => F.secretLaw κ)
      (fun κ => F.queryErrorLaw ((1 + 2) * 4) κ))
    (A : ℕ → List Bool → ProbComp ((Fin 3 → ZMod F.p) × (Fin 2 → Fin 3 → ZMod F.p)))
    (hA : ∀ (M : Matrix (Fin 2) (Fin 4) (ZMod F.p)) (γ : Fin 2 → ZMod F.p),
      IsPPT Turing.MultiTapeTM.encBool (fun κ qW => (fun yz =>
        decide (yz.1 ≠ D i₀ ∧ vReinsPIReVerify (vReinsPIReDigest M D) γ yz.1 yz.2 = true)) <$>
        A κ qW)) :
    Negligible (fun κ => Game.advantage
      (vReinsPIReCheatGame D i₀ (fun M γ => vReinsPIReClientViewAt F 4 2 M γ i₀ κ)
        (fun qW => ProbComp.eval (A κ qW)))
      (vReinsPIReCheatGame D i₀ (fun _ _ => vReinsPIReDummyView F 4 2 κ)
        (fun qW => ProbComp.eval (A κ qW)))) ∧
    ComputationallyIndistinguishable
      (vReinsPIReClientView F 4 2 i₀) (vReinsPIReClientView F 4 2 i₁) :=
  ⟨vReinsPIRe_computational_soundness_negligible_of_automorphCircularSecure
      F D i₀ hF hcirc hlwe A hA,
    vReinsPIRe_client_private_of_automorphCircularSecure F i₀ i₁ hF hcirc hlwe⟩

end CslibFrontierTests.Crypto.ComputationalPIRVReInsPIRe
