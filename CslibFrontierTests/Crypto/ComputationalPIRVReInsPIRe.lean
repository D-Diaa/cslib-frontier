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
2. **vReinsPIRe witnesses** (`p = 7, κ = 2, N = 4, W = 3, q = 65541` and `p = 2, κ = 1`): exact
   completeness of the honest protocol, concrete rejecting forgery and cheating-event satisfiability
   witnesses for `vReinsPIReVerify`, a direct valid-reply (`= 0`) witness for `vReinsPIReCheatGame`
   against `vReinsPIReIdealClientViewAt`, and a non-degenerate `vReinsPIReCheatGame` exact
   cheating-probability witness (`= 1 / 2 < 1` at `yBad ≠ D 0`) exercising `vReinsPIReVerify`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIRVReInsPIRe

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Probability
open scoped BigOperators NNReal ENNReal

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
vanishes) under an explicit nonzero-noise budget. -/
theorem witness_vReinsPIRe_p7_k2 (a : (c : Fin 3) → Fin 4 → Fin 4 → ZMod 65541)
    (ksk5A kskNegA : Fin 10 → Negacyclic (ZMod 65541) 4) :
    let prm := vParams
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
    yz.1 = D iStar ∧ (∀ c : Fin 2, yz.2 c = H c + γ c • D iStar) ∧
      vReinsPIReVerify H γ yz.1 yz.2 = true := by
  extract_lets prm D M γ iStar s_int s e5 eNeg kb H qry yz
  have hval : prm.Valid :=
    ⟨by decide, ⟨32770, by decide⟩, by decide, by decide, by decide, by decide, by decide⟩
  have hkb : InspiRING.IsKeyBundle (m := 2) (q := 65541) (ℓ := 10) 2 s kb e5 eNeg := by
    constructor <;> (intro _; simp only [kb, Ciphertext.phase]; rw [add_assoc, add_sub_cancel_left])
  have hmax : prm.maxHeight = 4 := by
    change Finset.univ.sup (fun _ : Fin 3 => 4) = 4
    decide
  have hms : asymModSwitchNoiseBound 65541 8192 4096 4 1 = 24 := by decide
  have hpk : InspiRING.packNoiseBound 2 2 10 1 = 1440 := by decide
  refine vReinsPIRe_complete prm hval rfl (fun _ => rfl) rfl 1 1 1 s_int
    (fun i => by fin_cases i <;> decide) kb e5 eNeg hkb (fun _ i => by fin_cases i <;> decide)
    (fun _ i => by fin_cases i <;> decide) D a (fun _ _ => 1) (fun _ _ => by decide) M γ iStar ?_
  rw [hmax]
  change 2 * 7 * (4 * (7 - 1) * 1 + 4 * (7 - 1) ^ 2 / 7 * (65541 % 7) +
    InspiRING.packNoiseBound 2 2 10 1 + asymModSwitchNoiseBound 65541 8192 4096 4 1) +
      2 * (7 - 1) * (65541 % 7) < 65541
  rw [hms, hpk]
  decide

private def vFamily : ReInsPIReFamily where
  m := fun _ => 2; q := fun _ => 65541; p := 7; bDec := fun _ => 2; ℓ := fun _ => 10
  qA := fun _ => 8192; qB := fun _ => 4096; ηS := some fun _ => 1
  ηKsk := fun _ => 1; ηE := fun _ => 1

/-- Concrete boundary witnesses for `vReinsPIReVerify` and `vReinsPIReCheatGame` (`p = 7, κ = 2,
N = 4, W = 3`, `vFamily` at `κ = 0`):
1. A forged record `yBad ≠ D iStar` paired with honest tags fails verification (`= false`).
2. Adapting the tags for a fixed `(M, γ)` witnesses that the cheating predicate
   `y' ≠ D iStar ∧ vReinsPIReVerify (M * D) γ y' z' = true` is satisfiable (`= true`).
3. On the valid-reply side, an adversary always returning `D iStar` wins `vReinsPIReCheatGame`
   against `vReinsPIReIdealClientViewAt` with probability `0`. -/
theorem witness_vReinsPIRe_verify_and_cheat_boundary :
    let : ∀ κ, NeZero (vFamily.q κ) := fun _ => ⟨by change (65541 : ℕ) ≠ 0; decide⟩
    let D : Matrix (Fin 4) (Fin 3) (ZMod 7) := !![1, 2, 3; 4, 5, 6; 2, 0, 4; 3, 6, 1]
    let M : Matrix (Fin 2) (Fin 4) (ZMod 7) := !![2, 1, 5, 3; 6, 4, 0, 2]
    let γ : Fin 2 → ZMod 7 := ![3, 5]
    let iStar : Fin 4 := ⟨2, by decide⟩
    let H := vReinsPIReDigest M D
    let yBad : Fin 3 → ZMod 7 := ![2, 0, 5]
    let zHonest : Fin 2 → Fin 3 → ZMod 7 := fun c => H c + γ c • D iStar
    let zCheat : Fin 2 → Fin 3 → ZMod 7 := fun c => H c + γ c • yBad
    yBad ≠ D iStar ∧
      vReinsPIReVerify H γ yBad zHonest = false ∧
      vReinsPIReVerify H γ yBad zCheat = true ∧
      Game.succProbability (vReinsPIReCheatGame D iStar
        (fun M' γ' => vReinsPIReIdealClientViewAt vFamily 4 2 M' γ' iStar 0)
        (fun _ => PMF.pure (D iStar, zHonest))) = 0 := by
  extract_lets instQ D M γ iStar H yBad zHonest zCheat
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hzero :
      vReinsPIReCheatGame D iStar
        (fun M' γ' => vReinsPIReIdealClientViewAt vFamily 4 2 M' γ' iStar 0)
        (fun _ => PMF.pure (D iStar, zHonest)) = PMF.pure false := by
    simp [vReinsPIReCheatGame, PMF.map, PMF.pure_bind, PMF.bind_const]
  rw [hzero]
  simp [Game.succProbability]

/-- Non-degenerate `vReinsPIReCheatGame` exact cheating-probability witness (`p = 2, κ = 1,
N = 1, W = 1`): when an adversary returns `yBad2 ≠ D2 0`, `vReinsPIReCheatGame` exercises
`vReinsPIReVerify` across all `(M, γ)` and attains exact probability `1 / 2 < 1`. -/
theorem witness_vReinsPIRe_cheatGame_p2_tight :
    let D2 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
    let yBad2 : Fin 1 → ZMod 2 := ![0]
    let zZero : Fin 1 → Fin 1 → ZMod 2 := fun _ => ![0]
    yBad2 ≠ D2 0 ∧
      ((Game.succProbability (vReinsPIReCheatGame D2 0 (fun _ _ => PMF.pure ([] : List Bool))
        (fun _ => PMF.pure (yBad2, zZero))) : ℝ≥0) : ℝ) = 1 / 2 ∧
      ((1 / (2 : ℝ)) ^ 1 : ℝ) < 1 := by
  extract_lets D2 yBad2 zZero
  refine ⟨by decide, ?_, by norm_num⟩
  rw [Game.coe_succProbability]
  have hgame :
      vReinsPIReCheatGame D2 0 (fun _ _ => PMF.pure ([] : List Bool))
          (fun _ => PMF.pure (yBad2, zZero)) =
        (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2))).map
          fun mg => decide (yBad2 ≠ D2 0 ∧
            vReinsPIReVerify (vReinsPIReDigest mg.1 D2) mg.2 yBad2 zZero = true) := by
    simp [vReinsPIReCheatGame, PMF.map]
    rfl
  have htot : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2)) = 4 := by decide
  have hcnt : (Finset.univ.filter fun mg : Matrix (Fin 1) (Fin 1) (ZMod 2) × (Fin 1 → ZMod 2) =>
      yBad2 ≠ D2 0 ∧
        vReinsPIReVerify (vReinsPIReDigest mg.1 D2) mg.2 yBad2 zZero = true).card = 2 := by
    decide
  rw [hgame, PMF.map_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, htot, eq_comm (a := true), decide_eq_true_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcnt]
  simp only [Nat.cast_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_inv]
  norm_num

end CslibFrontierTests.Crypto.ComputationalPIRVReInsPIRe
