/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Vacuity Witnesses for EpochPIR

External `module` witnesses (without `import all`) for `EpochPIR.Core` and `EpochPIR.Security`
at parameters `d = 4, d' = 8, B = 2, r = 1, q = 32, q' = 16, p = 2, Q = 65537`:

1. **Rotated-secret transpose & bivariate hint product**: verifies
   `mul_rotMatrix_row_eq_negacyclicRev`, `hintProduct_eq_bivariateNegacyclicMul`, and width-`2`
   windowed slicing (`sum_hintWindowProduct_eq_hintProduct`).
2. **End-to-end 4-query epoch retrieval**: exercises `epochPIR_colSelect_phase_and_noise_le` and
   `cmuxRowSelector_deterministic_correct` with nonzero LWE, `CoeffExpansion`, and RGSW noise
   and `cmuxRowNoiseBound` + `colSelectNoiseBound` strictly below `65537`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ComputationalPIREpochPIR

open scoped BigOperators
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
open Cslib.Crypto.RLWE.InspiRING Cslib.Crypto.Protocols.PIR.Computational

/-- Concrete EpochPIR witness secret `s_int = ![1, 0, 1, 0] ∈ Negacyclic ℤ 4`
(`B_s = 1`, `‖s_int‖₁ = 2`). -/
private def epWitnessSInt : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, 1, 0]

/-- Concrete zero-padded secret `s_pad ∈ Negacyclic (ZMod 16) 8`. -/
private def epWitnessSPad : Negacyclic (ZMod 16) 8 :=
  Negacyclic.ofCoeffs ![1, 0, 1, 0, 0, 0, 0, 0]

/-- Concrete RLWE secret key `z_int ∈ Negacyclic ℤ 8` (`B_z = 1`). -/
private def epWitnessZInt : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs ![1, 0, -1, 0, 0, 1, 0, 0]

/-- Concrete RLWE secret key `z ∈ Negacyclic (ZMod 65537) 8`. -/
private def epWitnessZ : Negacyclic (ZMod 65537) 8 := castPoly epWitnessZInt

/-- Concrete `2 × 4` SimplePIR matrix `A` over `ZMod 32`. -/
private def epWitnessA : Matrix (Fin 2) (Fin 4) (ZMod 32) := ![![3, 5, 7, 11], ![13, 17, 19, 23]]

/-- Concrete `2 × 8 × 4` partitioned database `D` over `ZMod 2` (`B = 2, d' = 8, d = 4`). -/
private def epWitnessD : Fin 2 → Fin 8 → Fin 4 → ZMod 2 :=
  fun b i t => (((b.val + 1) * (i.val + 1) + t.val) : ZMod 2)

/-- Concrete `2 × 8 × 4` SimplePIR hint table `H` over `ZMod 32` (`q = 32`). -/
private def epWitnessH : Fin 2 → Fin 8 → Fin 4 → ZMod 32 :=
  fun b i t => (((3 * b.val + 5 * i.val + 7 * t.val + 1) % 32 : ℕ) : ZMod 32)

/-- Concrete nonzero LWE query noise `e_k` for each epoch query `k : Fin 4` (`‖D *ᵥ e_k‖_∞ ≤ 1`). -/
private def epWitnessEK : Fin 4 → Fin 4 → ℤ := fun k t => if t = k then 1 else 0

/-- Concrete initial `CoeffExpansion.expand` noise `e_0 ∈ Negacyclic ℤ 8` (`B_0 = 1`). -/
private def epWitnessE0 : Negacyclic ℤ 8 := Negacyclic.ofCoeffs ![1, 0, -1, 0, 1, 0, -1, 0]

/-- Concrete `CoeffExpansion.expand` mask `a_s ∈ Negacyclic (ZMod 65537) 8`. -/
private def epWitnessMask : Negacyclic (ZMod 65537) 8 :=
  Negacyclic.ofCoeffs ![17, 43, 91, 128, 5, 77, 199, 211]

/-- Concrete `CoeffExpansion` Galois KSK masks for `m = 2, m' = 3, b_dec = 2, ℓ = 9, Q = 65537`. -/
private def epWitnessKskA : Fin 2 → Fin 9 → Negacyclic (ZMod 65537) 8 :=
  fun r j => Negacyclic.ofCoeffs fun i =>
    (((r.val + 1) * 13 + j.val * 7 + i.val * 5 + 1 : ℕ) : ZMod 65537)

/-- Concrete clean `ExpandKey 2 3 65537 9` for the end-to-end witness. -/
private def epWitnessKskClean : ExpandKey 2 3 65537 9 where
  keys r :=
    let hk : Odd (2 ^ 3 / 2 ^ r.val + 1) :=
      odd_two_pow_div_add_one (Nat.lt_of_lt_of_le r.isLt (by decide))
    ⟨fun j =>
      ⟨epWitnessKskA r j, epWitnessKskA r j * epWitnessZ +
        (2 ^ (j.val * 2) : ZMod 65537) • galoisAutomorph (2 ^ 3 / 2 ^ r.val + 1) hk epWitnessZ⟩⟩

/-- Concrete packed `ct_s` encrypting `epWitnessSPad` under `epWitnessZ` with noise
`epWitnessE0`. -/
private def epWitnessCtS : Ciphertext 8 65537 where
  mask := epWitnessMask
  body := epWitnessMask * epWitnessZ +
    queryScale 16 65537 2 • castPoly (BFV.plainLift epWitnessSPad) + castPoly epWitnessE0

/-- Concrete nonzero RGSW noise (`B_rgsw = 1`) for `cmuxRowSelect`. -/
private def epWitnessRgswE : Fin 9 → Negacyclic ℤ 8 :=
  fun j => Negacyclic.ofCoeffs fun i => if i.val = j.val % 8 then (-1) ^ j.val else 0

/-- Concrete RGSW mask polynomial vector for `cmuxRowSelect`. -/
private def epWitnessRgswA (tag : ℕ) : Fin 9 → Negacyclic (ZMod 65537) 8 := fun j =>
  Negacyclic.ofCoeffs fun i => ((tag * 19 + j.val * 11 + i.val * 3 + 2 : ℕ) : ZMod 65537)

/-- Concrete target schedule `(bStar_k, lStar_k, jStar_k)` across all `4` epoch queries
`k = 0, 1, 2, 3`. -/
private def epWitnessSchedule : Fin 4 → Fin 2 × Fin 8 × Fin 4
  | 0 => (0, 3, 2) | 1 => (1, 5, 0) | 2 => (0, 7, 3) | 3 => (1, 1, 1)

/-- Concrete non-vacuity witness (`d = 4, d' = 8, B = 2, r = 1, q = 32, q' = 16, p = 2, Q = 65537`):
verifies `mul_rotMatrix_row_eq_negacyclicRev`, `hintProduct_eq_bivariateNegacyclicMul`, `w = 2 ∣ 4`
windowed slicing, and end-to-end `cmuxRowSelector` retrieval across all `4` epoch queries. -/
theorem witness_epochPIR_d4_d'8_B2_Q65537 :
    (2 ^ 1 ∣ 32 ∧ 2 ∣ 32 / 2 ^ 1 ∧ Odd 65537 ∧ 65537 ≡ 1 [MOD 16] ∧ 65537 ≤ 2 ^ (9 * 2)) ∧
    (∀ (r : Fin 2) (k : Fin 4),
      (epWitnessA * rotMatrix (castPoly (q := 32) epWitnessSInt).coeffs) r k =
        (Negacyclic.ofCoeffs (epWitnessA r) *
          negacyclicRev (castPoly (q := 32) epWitnessSInt).coeffs).coeffs k) ∧
    (∀ (b : Fin 2) (k : Fin 4),
      (hintBivariatePoly (Q := 65537) (by decide) (roundHint 1 32 epWitnessH) b *
        negacyclicRev fun j => (expand (by decide : 2 ≤ 3) 2 epWitnessKskClean
          epWitnessCtS j).mask).coeffs k =
        (hintProduct (by decide) (expand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS)
          (roundHint 1 32 epWitnessH) b k).mask ∧
      (∑ u : Fin (4 / 2), (hintWindowProduct (by decide) 2
        (expand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS)
        (roundHint 1 32 epWitnessH) b u k).mask) =
        (hintProduct (by decide) (expand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS)
          (roundHint 1 32 epWitnessH) b k).mask) ∧
    (∀ k : Fin 4,
      let (bStar, lStar, jStar) := epWitnessSchedule k
      let sel : Fin 1 → RGSWCiphertext 8 65537 9 := fun _ =>
        rgswEncrypt 2 epWitnessZ (if bStar.val.testBit 0 then 1 else 0)
          (epWitnessRgswA (2 * k.val + 1)) (epWitnessRgswA (2 * k.val + 2))
          epWitnessRgswE epWitnessRgswE
      let C_mono : RGSWCiphertext 8 65537 9 :=
        rgswEncrypt 2 epWitnessZ (negacyclicMonomial (2 * 8 - lStar.val))
          (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
          epWitnessRgswE epWitnessRgswE
      let K := expand (by decide : 2 ≤ 3) 2 epWitnessKskClean epWitnessCtS
      let H' := roundHint 1 32 epWitnessH
      let W := fun b : Fin 2 => hintProduct (by decide) K H' b k
      let ans : Fin 2 → Fin 8 → ZMod 32 := fun b i =>
        epWitnessH b i ⬝ᵥ epochSecret (castPoly (q := 32) epWitnessSInt) k +
          ∑ t : Fin 4, ((epWitnessD b i t).val : ZMod 32) * (epWitnessEK k t : ZMod 32) +
          ((32 / 2 : ℕ) : ZMod 32) * ((epWitnessD b i jStar).val : ZMod 32)
      let C := fun b : Fin 2 => colSelect (roundAns 1 32 ans b) (W b)
      cmuxRowDecode (by decide) epWitnessZ (cmuxRowSelect 1 2 9 16384 8192 sel C_mono C) =
        epWitnessD bStar lStar jStar) := by
  have hm : (2 : ℕ) ≤ 3 := by decide
  have hksk : IsExpandKey hm 2 epWitnessZ epWitnessKskClean 0 := fun r => by
    refine ⟨fun _ => 0, fun j => ?_, fun _ i => by simp⟩
    simp only [epWitnessKskClean, stepAutomorph, Ciphertext.phase, map_zero, add_zero]
    ring
  have hct_s : epWitnessCtS.phase epWitnessZ =
      queryScale 16 65537 2 • castPoly (BFV.plainLift epWitnessSPad) + castPoly epWitnessE0 := by
    simp only [epWitnessCtS, Ciphertext.phase]; ring
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    fun r k => mul_rotMatrix_row_eq_negacyclicRev epWitnessA _ r k,
    fun b k => ⟨(hintProduct_eq_bivariateNegacyclicMul (by decide)
        (expand hm 2 epWitnessKskClean epWitnessCtS) (roundHint 1 32 epWitnessH) b k).1,
      (sum_hintWindowProduct_eq_hintProduct (by decide) (by decide : 2 ≠ 0)
        (by decide : 2 ∣ 4) _ _ b k).1⟩,
    fun k => ?_⟩
  dsimp only
  let bStar := (epWitnessSchedule k).1
  let lStar := (epWitnessSchedule k).2.1
  let jStar := (epWitnessSchedule k).2.2
  have he_De : ∀ (b : Fin 2) (i : Fin 8),
      |∑ t : Fin 4, ((epWitnessD b i t).val : ℤ) * epWitnessEK k t| ≤ (1 : ℕ) :=
    fun b i => by fin_cases k <;> fin_cases b <;> fin_cases i <;> decide
  have : NeZero (32 / 2 ^ 1) := ⟨by decide⟩
  have hC := epochPIR_colSelect_phase_and_noise_le (v := 1) (q := 32) (r := 1) (p := 2) (b_dec := 2)
    (ℓ := 9) (B_ksk := 0) (B_0 := 1) (B_s := 1) (B_De := 1) hm (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) epWitnessZ epWitnessSInt
    (fun j => by fin_cases j <;> decide) epWitnessSPad
    (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
    (fun j => by
      fin_cases j <;>
        simp only [Nat.reducePow, Nat.reduceDiv, Fin.zero_eta, Fin.reduceFinMk,
          Fin.reduceCastLE, Fin.castLE_zero, coeffs_mapPoly, BFV.coeffs_plainLift,
          ZMod.natCast_val, eq_intCast, ZMod.intCast_cast] <;>
        decide)
    epWitnessKskClean hksk epWitnessCtS epWitnessE0 hct_s
    (fun i => by fin_cases i <;> decide) epWitnessD epWitnessH k jStar (epWitnessEK k) he_De
    (by decide)
  choose e_Col hC_ph hC_bd using hC
  have hs_l1 : (∑ t : Fin 4, (epWitnessSInt.coeffs t).natAbs) = 2 := by decide
  have hrgsw_bd : ∀ (j : Fin 9) (i : Fin 8), |(epWitnessRgswE j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  let sel : Fin 1 → RGSWCiphertext 8 65537 9 := fun _ =>
    rgswEncrypt 2 epWitnessZ (if bStar.val.testBit 0 then 1 else 0)
      (epWitnessRgswA (2 * k.val + 1)) (epWitnessRgswA (2 * k.val + 2))
      epWitnessRgswE epWitnessRgswE
  let C_mono : RGSWCiphertext 8 65537 9 :=
    rgswEncrypt 2 epWitnessZ (negacyclicMonomial (2 * 8 - lStar.val))
      (epWitnessRgswA (2 * k.val + 10)) (epWitnessRgswA (2 * k.val + 11))
      epWitnessRgswE epWitnessRgswE
  have hdet := cmuxRowSelector_deterministic_correct (d' := 8) (Q := 65537) (p := 2) (v := 1)
    (bDec := 2) (ℓ := 9) (qA := 16384) (qB := 8192) (B_rgsw := 1) (B_z := 1)
    (B_in := colSelectNoiseBound 16 65537 (hintRoundingNoiseBound 1 1 2)
      (hintProductNoiseBound 4 8 16 65537 1 (4 * 1 + 3 * (9 * 8 * (2 ^ 2 - 1) * 0))))
    (by decide) (by decide) (by decide) (by decide) epWitnessZInt
    (fun i => by fin_cases i <;> decide) bStar lStar sel
    (fun _ => epWitnessRgswE) (fun _ => epWitnessRgswE)
    (fun lvl => by fin_cases lvl; exact isRGSW_rgswEncrypt _ _ _ _ _ _ _)
    (fun _ => hrgsw_bd) (fun _ => hrgsw_bd) C_mono epWitnessRgswE epWitnessRgswE
    (isRGSW_rgswEncrypt _ _ _ _ _ _ _) hrgsw_bd hrgsw_bd
    (fun b => Negacyclic.ofCoeffs fun i => epWitnessD b i jStar) _ e_Col hC_ph
    (fun b i => by simpa [hs_l1] using hC_bd b i) (by decide)
  simpa [bStar, lStar, jStar, sel, C_mono, epWitnessZ] using hdet

end CslibFrontierTests.Crypto.ComputationalPIREpochPIR
