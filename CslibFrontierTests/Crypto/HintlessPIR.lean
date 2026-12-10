/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses for HintlessPIR

External-module client tests for `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR`:

* Direct HintlessPIR non-vacuity witness at `r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 65537`
  verifying `Valid`, `hintSize = 0` (eliminating SimplePIR's 40-bit hint), exact online
  communication `448` bits, and `hintlessPIR_correct` with nonzero LWE and RLWE noise (`B_e = 1`,
  `B_rlwe = 1`).
* InspiRING 2-KSK response-packing witness at `r = 4, c = 4, n = 2, d = 4, B = 1, q = 32`,
  `Q = 1048575` (`b_dec = 5, ℓ = 4, B_ksk = 1, B_slot = 1`) verifying `hintlessPackedPIR_correct`
  with nonzero KSK, slot, and SimplePIR noise.
-/
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING
open Cslib.Crypto.Protocols.PIR.Computational Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open scoped _root_.Matrix

private def hintlessWitnessParams : HintlessPIRParams where
  r := 4
  c := 4
  n := 2
  B := 1
  w := 5
  m := 2
  Q := 65537

/-- Concrete non-vacuity witness for `hintlessPIR_correct` and `hintlessPIR_zero_hint_comm` at
`r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 65537` with nonzero LWE/RLWE errors. -/
example
    (D : Fin 4 × Fin 4 → Fin (2 ^ 1))
    (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 5)))
    (s : Fin 2 → ZMod (2 ^ 5))
    (s_rlwe : Negacyclic (ZMod 65537) (2 ^ 2))
    (a_rlwe : Fin 2 → Negacyclic (ZMod 65537) (2 ^ 2))
    (i j : Fin 4) :
    let P := hintlessWitnessParams
    let e : Fin 4 → ℤ := ![-1, 1, -1, 1]
    let e_rlwe : Fin 2 → Negacyclic ℤ (2 ^ 2) :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]]
    let q := hintlessQuery P A s (fun k => ((s k).val : ℤ)) e j s_rlwe a_rlwe e_rlwe
    P.Valid ∧ P.hintSize = 0 ∧
      (Cslib.Matrix.toBinary (simplePIRHint D A)).length = 40 ∧
      (serializeHintlessQueryFixed q).length +
        (serializeHintlessAnswerFixed (hintlessAnswer P D A q)).length = 448 ∧
      hintlessDecode P s_rlwe (hintlessAnswer P D A q) i = D (i, j) := by
  dsimp only
  have hvalid : hintlessWitnessParams.Valid :=
    ⟨by decide, by decide, ⟨32768, by decide⟩, by decide⟩
  have : NeZero hintlessWitnessParams.Q := HintlessPIRParams.neZero_Q hvalid
  have hcomm := hintlessPIR_zero_hint_comm hintlessWitnessParams D A
    (hintlessQuery hintlessWitnessParams A s (fun k => ((s k).val : ℤ)) ![-1, 1, -1, 1] j
      s_rlwe a_rlwe ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]])
  have hcomm448 : hintlessOnlineCommBits hintlessWitnessParams = 448 := by decide
  refine ⟨hvalid, hcomm.1, by simp, hcomm.2.2.2.2.trans hcomm448, ?_⟩
  refine hintlessPIR_correct hintlessWitnessParams D A s (fun k => ((s k).val : ℤ))
    ![-1, 1, -1, 1] s_rlwe a_rlwe
    ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, -1, 1, 0]]
    i j 1 31 1 (by decide) ?_ ?_ ?_ ?_ (by decide) (by decide)
  · intro k; fin_cases k <;> decide
  · intro k; exact (Int.cast_natCast (s k).val).trans (ZMod.natCast_zmod_val (s k))
  · intro k
    have hlt : (s k).val < 32 := ZMod.val_lt (s k)
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  · intro k t; fin_cases k <;> fin_cases t <;> decide

/-- Concrete non-vacuity witness for `hintlessPackedPIR_correct` (InspiRING 2-KSK packing) at
`r = 4, c = 4, n = 2, d = 4, B = 1, q = 32, Q = 1048575` (`b_dec = 5`, `ℓ = 4`, `B_ksk = 1`,
`B_slot = 1`), with sharp packing noise `≤ 5952` and combined bound `382914 < 1048575`. -/
example
    (D : Fin 4 × Fin 4 → Fin (2 ^ 1))
    (A : _root_.Matrix (Fin 4) (Fin 2) (ZMod (2 ^ 5)))
    (s : Fin 2 → ZMod (2 ^ 5)) (i j : Fin 4)
    (s_rlwe : Negacyclic (ZMod 1048575) (2 ^ 2))
    (a_crs : Fin (2 ^ 2) → Fin (2 ^ 2) → ZMod 1048575)
    (ksk5A kskNegA : Fin 4 → Negacyclic (ZMod 1048575) (2 ^ 2)) :
    let P : HintlessPIRParams := ⟨4, 4, 2, 1, 5, 2, 1048575⟩
    let e5 : Fin 4 → Negacyclic ℤ (2 ^ 2) := fun _ => Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let eNeg : Fin 4 → Negacyclic ℤ (2 ^ 2) := fun _ => Negacyclic.ofCoeffs ![0, 1, 0, -1]
    let kb : KeyBundle (2 ^ 2) 1048575 4 :=
      { ksk5 := ⟨fun r =>
          ⟨ksk5A r, ksk5A r * s_rlwe +
            (2 ^ (r.val * 5) : ZMod 1048575) • galoisAutomorph 5 odd_five s_rlwe +
            castPoly (e5 r)⟩⟩
        kskNeg := ⟨fun r =>
          ⟨kskNegA r, kskNegA r * s_rlwe +
            (2 ^ (r.val * 5) : ZMod 1048575) •
              galoisAutomorph (2 * 2 ^ 2 - 1) (odd_two_mul_two_pow_sub_one 2) s_rlwe +
            castPoly (eNeg r)⟩⟩ }
    let b_online : Fin (2 ^ 2) → ZMod 1048575 := fun t =>
      a_crs t ⬝ᵥ s_rlwe.coeffs +
        (((P.rlweScale : ℤ) * (((simplePIRHint D A *ᵥ s) t).val : ℤ) + 1 : ℤ) : ZMod 1048575)
    let ct_packed := hintlessPackResponse P 5 a_crs kb b_online
    let hint_rec : ZMod P.q :=
      (bfvRoundDecode P.Q P.q ((ct_packed.phase s_rlwe).coeffs i).val : ZMod P.q)
    let ans := simplePIROnlineAnswer D (simplePIROnlineQuery P.B A s (fun _ => -1) j)
    let res := (ans i - hint_rec).val
    (⟨lweDecodeBlock P.w P.B res, lweDecodeBlock_lt P.w P.B res⟩ : Fin (2 ^ 1)) = D (i, j) := by
  intro P e5 eNeg kb b_online ct_packed hint_rec ans res
  have hvalid : P.Valid := ⟨by decide, by decide, ⟨524287, by decide⟩, by decide⟩
  have hti : (⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩ : Fin (2 ^ 2)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hres := hintlessPackedPIR_correct P (ℓ := 4) (B_ksk := 1) (B_slot := 1)
    (B_e := 1) hvalid 5 (by norm_num [P]) D A s (fun _ => -1) i j s_rlwe kb e5 eNeg
    ⟨fun _ => by simp only [kb, Ciphertext.phase]; abel,
      fun _ => by simp only [kb, Ciphertext.phase]; abel⟩
    (fun _ t => by fin_cases t <;> decide) (fun _ t => by fin_cases t <;> decide)
    a_crs b_online 1 (by dsimp only [b_online]; rw [add_sub_cancel_left, hti]; rfl)
    (by decide) (fun _ => by decide) (by norm_num [P]) (by norm_num [P, packNoiseBound])
  apply Fin.ext
  have hval := congrArg Fin.val hres
  dsimp only [ct_packed, hint_rec, ans, res] at hval ⊢
  rwa [hti] at hval

end CslibFrontierTests.Crypto.HintlessPIR
