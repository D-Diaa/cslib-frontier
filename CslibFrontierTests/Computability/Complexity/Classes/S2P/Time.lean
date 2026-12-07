/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.S2P.Time
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `S2P.Time`

Concrete client and non-vacuity checks for `S2TIME`, `O2TIME`, `S2E`, `O2E`, `S2EXP`, `S2QP`,
`O2QP`, their polynomial-time unions (`S₂P`, `O₂P`), the padded `O₂TIME` bridge, `O₂E = S₂E`, and
the quadratic circuit upper bound `O₂TIME(t) ⊆ SIZE(O((t(n) + n + 1) ^ 2))`.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.S2P.Time

open Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-- Concrete language `A = {x | x.getD 0 false = true}` (with member `[true]` and non-member
`[false]`) exercises `mem_O2P_iff_exists_mem_O2TIME`, `mem_S2P_iff_exists_mem_S2TIME`,
`O2TIME_subset_S2TIME`, `S2TIME_subset_SigmaTwoTIME`, complement closure, `O2E_eq_S2E`,
`O2TIME_subset_SIZE_sq`, and membership in `S2EXP`, `S2QP`, and `O2QP`. -/
example :
    let A : Set (List Bool) := {x | x.getD 0 false = true}
    [true] ∈ A ∧ [false] ∉ A ∧
    (∃ k, A ∈ O2TIME encBits (· ^ k) ∧ Aᶜ ∈ O2TIME encBits (· ^ k) ∧
      A ∈ S2TIME encBits (· ^ k) ∧ Aᶜ ∈ S2TIME encBits (· ^ k) ∧
      A ∈ SigmaTwoTIME encBits (· ^ k) ∧ A ∈ S2P encBits ∧
      ∃ C, (A : Language Bool) ∈ SIZE (fun n => C * (n ^ k + n + 1) ^ 2)) ∧
    A ∈ O2E encBits ∧ A ∈ S2E encBits ∧ A ∈ S2EXP encBits ∧
    A ∈ O2QP encBits ∧ A ∈ S2QP encBits := by
  intro A
  have hP : A ∈ P encBits := ⟨fun x => x.getD 0 false, by polytime, fun _ => Iff.rfl⟩
  obtain ⟨k, hOk⟩ := mem_O2P_iff_exists_mem_O2TIME.mp (P_subset_O2P hP)
  have hSk : A ∈ S2TIME encBits (· ^ k) := O2TIME_subset_S2TIME hOk
  have hpow_exp (n : ℕ) : n ^ k ≤ 2 ^ (k * n) := by
    calc n ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      _ = 2 ^ (k * n) := by rw [← pow_mul, Nat.mul_comm]
  have hO2E : A ∈ O2E encBits :=
    Set.mem_iUnion.mpr ⟨k, O2TIME_mono hpow_exp hOk⟩
  have hS2EXP : A ∈ S2EXP encBits := by
    refine Set.mem_iUnion.mpr ⟨2, S2TIME_mono_of_le_mul_add (C := 2 ^ (k ^ 2)) (fun n => ?_) hSk⟩
    have hkn : k * n ≤ k ^ 2 + n ^ 2 := by
      rcases le_total n k with h | h <;> nlinarith
    calc n ^ k ≤ 2 ^ (k * n) := hpow_exp n
      _ ≤ 2 ^ (k ^ 2 + n ^ 2) := Nat.pow_le_pow_right (by norm_num) hkn
      _ = 2 ^ (k ^ 2) * 2 ^ (n ^ 2) := pow_add 2 _ _
      _ ≤ 2 ^ (k ^ 2) * 2 ^ (n ^ 2) + 2 ^ (k ^ 2) := Nat.le_add_right _ _
  have hO2QP : A ∈ O2QP encBits := by
    refine Set.mem_iUnion.mpr ⟨2 * k, Set.mem_iUnion.mpr ⟨1, O2TIME_mono (fun n => ?_) hOk⟩⟩
    have hlog_pos : 1 ≤ Nat.log 2 (n + 2) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
    have hn : n ≤ 2 ^ (2 * Nat.log 2 (n + 2)) :=
      (by omega : n ≤ n + 2).trans (hlt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    calc n ^ k ≤ (2 ^ (2 * Nat.log 2 (n + 2))) ^ k := Nat.pow_le_pow_left hn k
      _ = 2 ^ (2 * k * (Nat.log 2 (n + 2)) ^ 1) := by
          rw [pow_one, ← pow_mul]; congr 1; ring
  have hS2QP : A ∈ S2QP encBits := by
    rcases Set.mem_iUnion.mp hO2QP with ⟨c, hc⟩
    rcases Set.mem_iUnion.mp hc with ⟨d, hd⟩
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨d, O2TIME_subset_S2TIME hd⟩⟩
  refine ⟨rfl, by decide, ⟨k, hOk, compl_mem_O2TIME_iff.mpr hOk, hSk,
    compl_mem_S2TIME_iff.mpr hSk, S2TIME_subset_SigmaTwoTIME hSk,
    mem_S2P_iff_exists_mem_S2TIME.mpr ⟨k, hSk⟩, O2TIME_subset_SIZE_sq hOk⟩,
    hO2E, O2E_eq_S2E ▸ hO2E, hS2EXP, hO2QP, hS2QP⟩

/-- Concrete instantiation of `exists_padded_O2TIME_exp` and concrete encoding length checks for
`encCertTriple` and `encPaddedCertTriple`. -/
example :
    (encCertTriple encBits ([true], ([false], [true]))).length = 7 ∧
    (encPaddedCertTriple (([true], 2), ([false], [true]))).length = 15 ∧
    ∃ D d_poly, ({x : List Bool | x.getD 0 false = true} : Set (List Bool)) ∈
      O2TIME encBits (fun n => (n + 1) ^ d_poly + (n + 1) ^ D * 2 ^ (D * 0)) := by
  have hV : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × (List Bool × List Bool) => p.1.1.getD 0 false)
      encPaddedCertTriple encBool := by polytime
  obtain ⟨D, hD⟩ := exists_padded_O2TIME_exp (W := 0) hV
  obtain ⟨d_poly, hmem⟩ := hD (A := {x | x.getD 0 false = true})
    (ν := fun _ => 0) (by polytime) (fun n => ⟨[], [], by simp, by simp, fun x _ =>
      ⟨fun hx _ _ => hx, fun hx _ _ => Bool.eq_false_iff.mpr hx⟩⟩)
  exact ⟨by decide, by decide, D, d_poly, hmem⟩

end CslibFrontierTests.Computability.Complexity.Classes.S2P.Time
