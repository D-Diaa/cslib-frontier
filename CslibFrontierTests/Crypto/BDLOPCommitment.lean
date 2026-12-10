/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Commitment.BDLOP
import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Vacuity Witnesses for BDLOP Lattice Commitments

External-module tests for `CslibFrontier.Crypto.Computational.Commitment.BDLOP` (compiled without
`import all`):

* `bdlopSample_binding_witness`: concrete `d = 4, q = 17` instance checking `IsUnit` of `f_bar = 1`
  in `Negacyclic (ZMod 17) 4`, two valid relaxed openings of `bdlopCommit sampleKey` to distinct
  messages `0 ≠ 1`, and an explicit nonzero `ModuleSIS.IsSolution` via `bdlop_binding_of_moduleSIS`.
* `bdlopSample_opening_and_mulProof_witness`: exercises `bdlop_openingProof_complete`,
  `bdlop_openingProof_specialSound`, `bdlop_mulProof_complete`, and `bdlop_mulProof_relaxedSound`
  on `(1 + 2X)(3 + X) = 3 + 7X + 2X²` across the pairwise-unit challenge triple `(0, 1, 2)`.
-/

public section

namespace CslibFrontierTests.Crypto.BDLOPCommitment

open Cslib Cslib.Crypto

/-- First sample message polynomial `1 + 2X` over `ZMod 17`. -/
@[expose] def samplePoly1 : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![1, 2, 0, 0]

/-- Second sample message polynomial `3 + X` over `ZMod 17`. -/
@[expose] def samplePoly2 : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![3, 1, 0, 0]

/-- Product message polynomial `(1 + 2X)(3 + X) = 3 + 7X + 2X²` over `ZMod 17`. -/
@[expose] def samplePoly3 : Negacyclic (ZMod 17) 4 :=
  Negacyclic.ofCoeffs ![3, 7, 2, 0]

private theorem samplePoly_mul_eq : samplePoly3 = samplePoly1 * samplePoly2 := by
  ext i
  fin_cases i <;> decide

/-- Concrete `d = 4, q = 17, n_b = 1, l = 1, k = 2` BDLOP commitment key. -/
@[expose] def sampleKey : BDLOPKey 4 17 1 1 2 where
  A₁ := Matrix.of ![![(1 : Negacyclic (ZMod 17) 4).coeffs, -(1 : Negacyclic (ZMod 17) 4).coeffs]]
  A₂ := Matrix.of ![![(1 : Negacyclic (ZMod 17) 4).coeffs, 0]]

/-- Concrete short randomness vector `(1, 1)` of infinity norm `1`. -/
@[expose] def sampleVecOne : Fin 2 → Fin 4 → ℤ :=
  ![(1 : Negacyclic ℤ 4).coeffs, (1 : Negacyclic ℤ 4).coeffs]

private theorem sampleVecOne_bound (j : Fin 2) (i : Fin 4) : |sampleVecOne j i| ≤ (1 : ℕ) := by
  fin_cases j <;> fin_cases i <;> decide

/-- Concrete binding non-vacuity check at `d = 4, q = 17` producing a nonzero `ModuleSIS.IsSolution`
with infinity norm bound `2 * 4 * 1 * 1 = 8`. -/
theorem bdlopSample_binding_witness :
    IsUnit (bdlopCastPoly (q := 17) (1 : Negacyclic ℤ 4).coeffs) ∧
    ∃ z, ModuleSIS.IsSolution sampleKey.A₁ (2 * 4 * 1 * 1) z := by
  have hf : IsUnit (bdlopCastPoly (q := 17) (1 : Negacyclic ℤ 4).coeffs) := by
    rw [bdlopCastPoly_coeffs_one]
    exact isUnit_one
  refine ⟨hf, ?_⟩
  let com : BDLOPCommitment 4 17 1 1 := bdlopCommit sampleKey (castPolyVec sampleVecOne) 0
  have hopen1 : IsBDLOPRelaxedOpening sampleKey com (1 : Negacyclic ℤ 4).coeffs
      sampleVecOne 0 1 1 :=
    bdlopCommit_isBDLOPRelaxedOpening sampleKey sampleVecOne 0 le_rfl sampleVecOne_bound
  have hcom_eq : com = bdlopCommit sampleKey (castPolyVec (0 : Fin 2 → Fin 4 → ℤ))
      (fun _ => (1 : Negacyclic (ZMod 17) 4).coeffs) := by
    ext i x
    · fin_cases i; fin_cases x <;> decide
    · fin_cases i; fin_cases x <;> decide
  have hopen2 : IsBDLOPRelaxedOpening sampleKey com (1 : Negacyclic ℤ 4).coeffs
      0 (fun _ => (1 : Negacyclic (ZMod 17) 4).coeffs) 1 1 := by
    rw [hcom_eq]
    exact bdlopCommit_isBDLOPRelaxedOpening sampleKey 0 _ le_rfl (fun _ _ => by simp)
  have hne : (0 : Fin 1 → Fin 4 → ZMod 17) ≠ (fun _ => (1 : Negacyclic (ZMod 17) 4).coeffs) := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    simp only [Pi.zero_apply, Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte] at h0
    exact absurd h0 (by decide)
  exact ⟨_, bdlop_binding_of_moduleSIS sampleKey com hopen1 hopen2 hne⟩

/-- Concrete opening and multiplicative relation non-vacuity check at `d = 4, q = 17` across the
pairwise-unit challenge triple `(0, 1, 2)`. -/
theorem bdlopSample_opening_and_mulProof_witness :
    let com₁ := bdlopCommit sampleKey (castPolyVec sampleVecOne) (fun _ => samplePoly1.coeffs)
    let com₂ :=
      bdlopCommit sampleKey (castPolyVec (0 : Fin 2 → Fin 4 → ℤ)) (fun _ => samplePoly2.coeffs)
    let com₃ := bdlopCommit sampleKey (castPolyVec sampleVecOne) (fun _ => samplePoly3.coeffs)
    let c₀ : Fin 4 → ℤ := 0
    let c₁ : Fin 4 → ℤ := (1 : Negacyclic ℤ 4).coeffs
    IsBDLOPRelaxedOpening sampleKey com₁ (c₀ - c₁)
        (bdlopOpeningRespond 0 sampleVecOne c₀ - bdlopOpeningRespond 0 sampleVecOne c₁)
        (fun _ => samplePoly1.coeffs) 4 8 ∧
    ((∃ m₁ m₂ m₃,
        IsBDLOPRelaxedOpening sampleKey com₁ (c₀ - c₁)
          (bdlopOpeningRespond 0 sampleVecOne c₀ - bdlopOpeningRespond 0 sampleVecOne c₁) m₁ 4 8 ∧
        IsBDLOPRelaxedOpening sampleKey com₂ (c₀ - c₁)
          (bdlopOpeningRespond 0 0 c₀ - bdlopOpeningRespond 0 0 c₁) m₂ 4 8 ∧
        IsBDLOPRelaxedOpening sampleKey com₃ (c₀ - c₁)
          (bdlopOpeningRespond 0 sampleVecOne c₀ - bdlopOpeningRespond 0 sampleVecOne c₁) m₃ 4 8 ∧
        bdlopMsgPoly m₃ = bdlopMsgPoly m₁ * bdlopMsgPoly m₂) ∨
      ∃ z, ModuleSIS.IsSolution sampleKey.A₁ (8 * 4 * 2 * 4) z) := by
  let c₀ : Fin 4 → ℤ := 0
  let c₁ : Fin 4 → ℤ := (1 : Negacyclic ℤ 4).coeffs
  let c₂ : Fin 4 → ℤ := (2 : Negacyclic ℤ 4).coeffs
  have hc₀ : ∀ i, |c₀ i| ≤ (2 : ℕ) := fun i => by fin_cases i <;> decide
  have hc₁ : ∀ i, |c₁ i| ≤ (2 : ℕ) := fun i => by fin_cases i <;> decide
  have hc₂ : ∀ i, |c₂ i| ≤ (2 : ℕ) := fun i => by fin_cases i <;> decide
  have hb10 : ∀ j i, |bdlopOpeningRespond 0 sampleVecOne c₀ j i| ≤ 4 := fun j i => by
    fin_cases j <;> fin_cases i <;> decide
  have hb11 : ∀ j i, |bdlopOpeningRespond 0 sampleVecOne c₁ j i| ≤ 4 := fun j i => by
    fin_cases j <;> fin_cases i <;> decide
  have hb12 : ∀ j i, |bdlopOpeningRespond 0 sampleVecOne c₂ j i| ≤ 4 := fun j i => by
    fin_cases j <;> fin_cases i <;> decide
  have hb00 : ∀ j i, |bdlopOpeningRespond 0 (0 : Fin 2 → Fin 4 → ℤ) c₀ j i| ≤ 4 := fun j i => by
    fin_cases j <;> fin_cases i <;> decide
  have hb01 : ∀ j i, |bdlopOpeningRespond 0 (0 : Fin 2 → Fin 4 → ℤ) c₁ j i| ≤ 4 := fun j i => by
    fin_cases j <;> fin_cases i <;> decide
  have hb02 : ∀ j i, |bdlopOpeningRespond 0 (0 : Fin 2 → Fin 4 → ℤ) c₂ j i| ≤ 4 := fun j i => by
    fin_cases j <;> fin_cases i <;> decide
  have hu01 : IsUnit (bdlopCastPoly (q := 17) (c₀ - c₁)) := by
    rw [bdlopCastPoly_sub, bdlopCastPoly_zero, bdlopCastPoly_coeffs_one, zero_sub]
    exact isUnit_one.neg
  have hu02 : IsUnit (bdlopCastPoly (q := 17) (c₀ - c₂)) :=
    ⟨⟨_, (8 : Negacyclic (ZMod 17) 4), by ext i; fin_cases i <;> decide,
      by ext i; fin_cases i <;> decide⟩, rfl⟩
  have hu12 : IsUnit (bdlopCastPoly (q := 17) (c₁ - c₂)) :=
    ⟨⟨_, (-1 : Negacyclic (ZMod 17) 4), by ext i; fin_cases i <;> decide,
      by ext i; fin_cases i <;> decide⟩, rfl⟩
  have hop₀ := bdlop_openingProof_complete sampleKey sampleVecOne 0
    (fun _ => samplePoly1.coeffs) c₀ hb10
  have hop₁ := bdlop_openingProof_complete sampleKey sampleVecOne 0
    (fun _ => samplePoly1.coeffs) c₁ hb11
  have hmul₀ := bdlop_mulProof_complete sampleKey sampleVecOne 0 sampleVecOne 0 0 0
    samplePoly1 samplePoly2 samplePoly3 c₀ samplePoly_mul_eq hb10 hb00 hb10
  have hmul₁ := bdlop_mulProof_complete sampleKey sampleVecOne 0 sampleVecOne 0 0 0
    samplePoly1 samplePoly2 samplePoly3 c₁ samplePoly_mul_eq hb11 hb01 hb11
  have hmul₂ := bdlop_mulProof_complete sampleKey sampleVecOne 0 sampleVecOne 0 0 0
    samplePoly1 samplePoly2 samplePoly3 c₂ samplePoly_mul_eq hb12 hb02 hb12
  refine ⟨bdlop_openingProof_specialSound sampleKey _ _ _ hc₀ hc₁ hu01 hop₀ hop₁, ?_⟩
  rcases bdlop_mulProof_relaxedSound sampleKey _ _ _ _ hc₀ hc₁ hc₂ hu01 hu02 hu12
      hmul₀ hmul₁ hmul₂ with ⟨h1, h2, h3, hrel⟩ | hsis
  · exact Or.inl ⟨_, _, _, h1, h2, h3, hrel⟩
  · exact Or.inr hsis

end CslibFrontierTests.Crypto.BDLOPCommitment
