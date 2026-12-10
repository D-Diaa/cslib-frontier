/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.PSM
import CslibFrontier.Crypto.Protocols.MPC.CDS
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.FinCases

/-!
# Witnesses for Private Simultaneous Messages (PSM) and Conditional Disclosure of Secrets (CDS)

External non-vacuity and execution witnesses for `Cslib.Crypto.Protocols.MPC.PSM` and
`Cslib.Crypto.Protocols.MPC.CDS`:
* `fknAddPSM` over `ZMod 5` and `fknEqPSM 5` equality witness (`witness_fknEq_mod5`);
* `fknTruthTablePSM` correctness, privacy, and exact bit-complexity witness on `Fin 3`;
* `kilianMonoidPSM` 2-party AND and Barrington `S₅` NOT/AND witnesses;
* Bidirectional `cdsOfPSM` / `cdsOfPSMBool` and `AccessScheme ↔ CDSScheme` threshold witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PSM

open Cslib.BranchingPrograms Cslib.Circuits.Boolean
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability

/-- Concrete non-vacuity witness for `fknAddPSM (ZMod 5)`. -/
theorem witness_fknAdd_mod5 :
    (fknAddPSM (ZMod 5)).IsCorrect (fun x : Fin 2 → ZMod 5 => x 0 + x 1) ∧
      (fknAddPSM (ZMod 5)).IsPerfectlyPrivate (fun x : Fin 2 → ZMod 5 => x 0 + x 1) ∧
      (fknAddPSM (ZMod 5)).dec ((fknAddPSM (ZMod 5)).msg ![2, 4] 3) = 1 ∧
      (fknAddPSM (ZMod 5)).msgDist ![2, 4] = (fknAddPSM (ZMod 5)).msgDist ![1, 0] := by
  have hcorr := fknAddPSM_correct (ZMod 5)
  have hpriv := fknAddPSM_private (ZMod 5)
  refine ⟨hcorr, hpriv, ?_, (fknAddPSM (ZMod 5)).msgDist_eq_of_isPerfectlyPrivate hpriv (by decide)⟩
  change (2 + 3 : ZMod 5) + (4 - 3 : ZMod 5) = 1
  decide

/-- Concrete witness for `fknEqPSM 5` over `ZMod 5`: verifies exact correctness and privacy,
decodes `true` on `![2, 2]` and `false` on `![1, 3]`, and confirms identical message distributions
between distinct equal pairs and between distinct unequal pairs. -/
theorem witness_fknEq_mod5 :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (fknEqPSM 5).IsCorrect (fun x : Fin 2 → ZMod 5 => decide (x 0 = x 1)) ∧
      (fknEqPSM 5).IsPerfectlyPrivate (fun x : Fin 2 → ZMod 5 => decide (x 0 = x 1)) ∧
      (∀ m ∈ ((fknEqPSM 5).msgDist ![2, 2]).support, (fknEqPSM 5).dec m = true) ∧
      (∀ m ∈ ((fknEqPSM 5).msgDist ![1, 3]).support, (fknEqPSM 5).dec m = false) ∧
      (fknEqPSM 5).msgDist ![2, 2] = (fknEqPSM 5).msgDist ![4, 4] ∧
      (fknEqPSM 5).msgDist ![1, 3] = (fknEqPSM 5).msgDist ![0, 4] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcorr := fknEqPSM_correct 5
  have hpriv := fknEqPSM_private 5
  refine ⟨hcorr, hpriv,
    fun m hm => (hcorr _ m hm).trans (by decide),
    fun m hm => (hcorr _ m hm).trans (by decide),
    (fknEqPSM 5).msgDist_eq_of_isPerfectlyPrivate hpriv (by decide),
    (fknEqPSM 5).msgDist_eq_of_isPerfectlyPrivate hpriv (by decide)⟩

/-- Universal 2-party truth-table PSM witness on `(Fin 2) × (Fin 3) → Bool`: Alice sends 3 bits
(`2 ^ 3 = 8` messages) and Bob sends `⌈log₂ 3⌉ + 1 = 3` bits (`6` messages). -/
theorem witness_fknTruthTable_fin3 :
    let f : Bool × Fin 3 → Bool := fun p => p.1 && decide (p.2 = 2)
    (fknTruthTablePSM f).IsCorrect (fun xy => f (xy 0, xy 1)) ∧
      (fknTruthTablePSM f).IsPerfectlyPrivate (fun xy => f (xy 0, xy 1)) ∧
      Nat.clog 2 (Fintype.card (Fin 3 → Bool)) = 3 ∧
      Nat.clog 2 (Fintype.card (Fin 3 × Bool)) = 3 ∧
      (fknTruthTablePSM f).msgDist (psmPair false (2 : Fin 3)) =
        (fknTruthTablePSM f).msgDist (psmPair true (0 : Fin 3)) := by
  let f : Bool × Fin 3 → Bool := fun p => p.1 && decide (p.2 = 2)
  have hcorr := fknTruthTablePSM_correct f
  have hpriv := fknTruthTablePSM_private f
  have hbits := fknTruthTablePSM_comm_bits (Fin 3)
  refine ⟨hcorr, hpriv, ?_, ?_, (fknTruthTablePSM f).msgDist_eq_of_isPerfectlyPrivate hpriv rfl⟩
  · simpa [Fintype.card_fin] using hbits.1
  · have h2 := hbits.2
    simp only [Fintype.card_fin] at h2
    rw [h2]
    decide

private def kilianS5CycleA : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 1, 2, 3, 4] : List (Fin 5))

private def kilianS5CycleB : Equiv.Perm (Fin 5) :=
  List.formPerm ([0, 2, 4, 3, 1] : List (Fin 5))

private def kilianS5Comm : Equiv.Perm (Fin 5) :=
  kilianS5CycleA * kilianS5CycleB * kilianS5CycleA⁻¹ * kilianS5CycleB⁻¹

private def kilianS5AndProg : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
  let P₀ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 0 kilianS5CycleA 1)
  let P₁ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of (Instruction.cond 1 kilianS5CycleB 1)
  P₀ * P₁ * P₀.inv * P₁.inv

/-- Concrete witness for 2-party AND via `kilianMonoidPSM` over `Equiv.Perm (Fin 5)`: verifies
program length `4`, exact correctness and privacy on all 4 Boolean pairs, identical message
distributions across the three `false` pairs, and `BranchingProgram` size `5 * 120 = 600`. -/
theorem witness_kilian_S5_and :
    kilianS5AndProg.toList.length = 4 ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).IsCorrect
        (fun x : Fin 2 → Bool => x 0 && x 1) ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).IsPerfectlyPrivate
        (fun x : Fin 2 → Bool => x 0 && x 1) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![false, false]).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = false) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![false, true]).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = false) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![true, false]).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = false) ∧
      (∀ m ∈ ((kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![true, true]).support,
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).dec m = true) ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![false, false] =
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![false, true] ∧
      (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![false, true] =
        (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist ![true, false] ∧
      (psmBranchingProgramOfMonoid kilianS5AndProg kilianS5Comm).size = 600 := by
  have hlen : kilianS5AndProg.toList.length = 4 := by
    simp [kilianS5AndProg, FreeMonoid.toList_mul, MonoidProgram.length_inv]
  have hP0 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (0 : Fin 2) kilianS5CycleA 1))
      kilianS5CycleA (fun x : Fin 2 → Bool => x 0) := fun x => by
    cases hx : x 0 <;> simp [hx]
  have hP1 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (1 : Fin 2) kilianS5CycleB 1))
      kilianS5CycleB (fun x : Fin 2 → Bool => x 1) := fun x => by
    cases hx : x 1 <;> simp [hx]
  have hcomp : kilianS5AndProg.Computes kilianS5Comm (fun x : Fin 2 → Bool => x 0 && x 1) :=
    MonoidProgram.Computes.and hP0 hP1
  have hne : kilianS5Comm ≠ 1 := by decide
  have hcorr := kilianMonoidPSM_correct hne hcomp
  have hpriv := kilianMonoidPSM_private (by omega : 1 ≤ kilianS5AndProg.toList.length) hcomp
  have hbp := (psmBranchingProgramOfMonoid_spec hne hcomp).2
  refine ⟨hlen, hcorr, hpriv,
    fun m hm => (hcorr _ m hm).trans rfl,
    fun m hm => (hcorr _ m hm).trans rfl,
    fun m hm => (hcorr _ m hm).trans rfl,
    fun m hm => (hcorr _ m hm).trans rfl,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl,
    (kilianMonoidPSM kilianS5AndProg kilianS5Comm).msgDist_eq_of_isPerfectlyPrivate hpriv rfl, ?_⟩
  rw [hbp, hlen]
  decide

/-- Non-vacuity witness directly instantiating `barrington_and_not_psm` on concrete 1-instruction
5-cycle programs over `Equiv.Perm (Fin 5)` for `!x 0` and `x 0 && x 1`. -/
theorem witness_barrington_S5_not_and :
    let P₀ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of (Instruction.cond 0 kilianS5CycleA 1)
    let P₁ : MonoidProgram (Fin 2) Bool (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of (Instruction.cond 1 kilianS5CycleB 1)
    let Pnot := MonoidProgram.mulLeft kilianS5CycleA P₀.inv
    let Pand := P₀ * P₁ * P₀.inv * P₁.inv
    ((kilianMonoidPSM Pnot kilianS5CycleA).IsCorrect (fun x : Fin 2 → Bool => !x 0) ∧
      (kilianMonoidPSM Pnot kilianS5CycleA).IsPerfectlyPrivate (fun x : Fin 2 → Bool => !x 0)) ∧
    ((kilianMonoidPSM Pand kilianS5Comm).IsCorrect (fun x : Fin 2 → Bool => x 0 && x 1) ∧
      (kilianMonoidPSM Pand kilianS5Comm).IsPerfectlyPrivate
        (fun x : Fin 2 → Bool => x 0 && x 1)) := by
  have hσ : Equiv.Perm.IsFiveCycle kilianS5CycleA :=
    Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  have hcommEq : kilianS5Comm = List.formPerm ([0, 3, 2, 4, 1] : List (Fin 5)) := by decide
  have hcomm : Equiv.Perm.IsFiveCycle kilianS5Comm := by
    rw [hcommEq]
    exact Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  have hP0 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (0 : Fin 2) kilianS5CycleA 1))
      kilianS5CycleA (fun x : Fin 2 → Bool => x 0) := fun x => by
    cases hx : x 0 <;> simp [hx]
  have hP1 : MonoidProgram.Computes
      (FreeMonoid.of (Instruction.cond (1 : Fin 2) kilianS5CycleB 1))
      kilianS5CycleB (fun x : Fin 2 → Bool => x 1) := fun x => by
    cases hx : x 1 <;> simp [hx]
  exact barrington_and_not_psm hσ hcomm hP0 hP1 (by simp)

private noncomputable def twoOutOfTwoXorScheme :
    AccessScheme Bool Bool (Fin 2) (fun _ => Bool) where
  access := AccessStructure.threshold (Fin 2) 2
  sources := SourceClass.singleton (PMF.uniformOfFintype Bool)
  share k s
    | ⟨0, _⟩ => k
    | ⟨1, _⟩ => xor s k
  reconstruct S v :=
    if h : (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S then xor (v ⟨0, h.1⟩) (v ⟨1, h.2⟩) else false
  correct k s S hauth := by
    have h0 : (0 : Fin 2) ∈ S := by
      by_contra h0
      have hsub : S ⊆ {1} := fun i hi => by
        fin_cases i
        · contradiction
        · simp
      have hc := Finset.card_le_card hsub
      simp only [AccessStructure.threshold_authorized_iff, Finset.card_singleton] at hauth hc
      omega
    have h1 : (1 : Fin 2) ∈ S := by
      by_contra h1
      have hsub : S ⊆ {0} := fun i hi => by
        fin_cases i
        · simp
        · contradiction
      have hc := Finset.card_le_card hsub
      simp only [AccessStructure.threshold_authorized_iff, Finset.card_singleton] at hauth hc
      omega
    simp only [h0, h1, and_self, ↓reduceDIte]
    cases s <;> cases k <;> rfl
  view_indist P hP S hunauth s₀ s₁ := by
    rw [Set.mem_singleton_iff.mp hP]
    simp only [AccessStructure.threshold_authorized_iff, not_le] at hunauth
    have h01 : ¬ ((0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∈ S) := by
      rintro ⟨h0, h1⟩
      have hc : ({0, 1} : Finset (Fin 2)).card ≤ S.card :=
        Finset.card_le_card fun i hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> assumption
      have h2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
      omega
    by_cases h1 : (1 : Fin 2) ∈ S
    · have h0 : (0 : Fin 2) ∉ S := fun h0 => h01 ⟨h0, h1⟩
      let e : Bool ≃ Bool :=
        { toFun := fun k => xor (xor s₀ s₁) k
          invFun := fun k => xor (xor s₀ s₁) k
          left_inv := fun k => by cases s₀ <;> cases s₁ <;> cases k <;> rfl
          right_inv := fun k => by cases s₀ <;> cases s₁ <;> cases k <;> rfl }
      conv_lhs =>
        rw [AccessStructure.viewDistOf, ← PMF.uniformOfFintype_map_equiv e, _root_.PMF.map_comp]
      refine congrArg (fun g => (PMF.uniformOfFintype Bool).map g)
        (funext fun k => funext fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact False.elim (h0 hi)
      · change xor s₀ (xor (xor s₀ s₁) k) = xor s₁ k
        cases s₀ <;> cases s₁ <;> cases k <;> rfl
    · refine congrArg (fun g => (PMF.uniformOfFintype Bool).map g)
        (funext fun k => funext fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · rfl
      · exact False.elim (h1 hi)

/-- Concrete round-trip non-vacuity witness for `cds_of_accessScheme` and
`accessScheme_of_cds_threshold` over `2`-out-of-`2` XOR secret sharing. -/
theorem witness_cds_threshold_roundtrip :
    let cds := cdsOfAccessScheme twoOutOfTwoXorScheme (PMF.uniformOfFintype Bool)
    let pred := accessPred (AccessStructure.threshold (Fin 2) 2)
    cds.IsCorrect pred ∧ cds.IsPrivate pred ∧
      (cds.dec ![true, true] (cds.msg ![true, true] true false) = true) ∧
      (cds.dec ![true, true] (cds.msg ![true, true] false true) = false) ∧
      ¬ (AccessStructure.threshold (Fin 2) 2).authorized {0} ∧
      ∃ (scheme : AccessScheme Bool {r : Bool // r ∈ cds.randDist.support} (Fin 2)
          (fun _ => Option Bool)),
        scheme.access = AccessStructure.threshold (Fin 2) 2 ∧ scheme.PerfectlyPrivate := by
  let : DecidablePred twoOutOfTwoXorScheme.access.authorized := fun s =>
    inferInstanceAs (Decidable (2 ≤ s.card))
  have hbridge := cds_of_accessScheme twoOutOfTwoXorScheme (Set.mem_singleton _)
  have hrt := accessScheme_of_cds_threshold (t := 2)
    (cdsOfAccessScheme twoOutOfTwoXorScheme (PMF.uniformOfFintype Bool))
    (fun _ => none) hbridge.2.2 hbridge.1 hbridge.2.1
  exact ⟨hbridge.1, hbridge.2.1, by decide, by decide, by decide, _, hrt.1, hrt.2.1⟩

/-- Concrete `cds_of_psm_bool` non-vacuity witness instantiating a 1-bit `PSMScheme` via
`kilianMonoidPSM` over `Equiv.Perm (Fin 5)`. -/
theorem witness_cds_of_psm_bool :
    let P : (∀ _ : Fin 2, Bool) → Bool := fun x => x 0 && x 1
    let P₀ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of ⟨0, fun xs => if xs.1 && xs.2 then kilianS5CycleA else 1⟩
    let P₁ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
      FreeMonoid.of ⟨1, fun xs => if xs.1 then kilianS5CycleB else 1⟩
    let Pand := P₀ * P₁ * P₀.inv * P₁.inv
    let cds := cdsOfPSMBool (kilianMonoidPSM Pand kilianS5Comm)
    cds.IsCorrect P ∧ cds.IsPrivate P := by
  let P : (∀ _ : Fin 2, Bool) → Bool := fun x => x 0 && x 1
  let P₀ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of ⟨0, fun xs => if xs.1 && xs.2 then kilianS5CycleA else 1⟩
  let P₁ : MonoidProgram (Fin 2) (Bool × Bool) (Equiv.Perm (Fin 5)) :=
    FreeMonoid.of ⟨1, fun xs => if xs.1 then kilianS5CycleB else 1⟩
  let Pand := P₀ * P₁ * P₀.inv * P₁.inv
  have hP0 : P₀.Computes kilianS5CycleA (fun xs : Fin 2 → Bool × Bool => (xs 0).1 && (xs 0).2) :=
    fun _ => rfl
  have hP1 : P₁.Computes kilianS5CycleB (fun xs : Fin 2 → Bool × Bool => (xs 1).1) :=
    fun _ => rfl
  have hand := MonoidProgram.Computes.and hP0 hP1
  have hcomp : Pand.Computes kilianS5Comm (fun xs => P (fun i => (xs i).1) && (xs 0).2) := by
    intro xs
    rw [hand xs]
    cases h01 : (xs 0).1 <;> cases h11 : (xs 1).1 <;> cases h02 : (xs 0).2 <;>
      simp [P, h01, h11, h02, kilianS5Comm]
  have hne : kilianS5Comm ≠ 1 := by decide
  have hlen : 1 ≤ Pand.toList.length := by
    simp [Pand, P₀, P₁, FreeMonoid.toList_mul, MonoidProgram.length_inv]
  exact cds_of_psm_bool (kilianMonoidPSM Pand kilianS5Comm) P 0
    (kilianMonoidPSM_correct hne hcomp) (kilianMonoidPSM_private hlen hcomp)

/-- Concrete `cds_of_psm` non-vacuity witness for conditional release (`Option Bool`). -/
theorem witness_cds_of_psm_opt :
    let P : (Unit → Bool) → Bool := fun x => x ()
    let psm : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Unit (Option Bool) :=
      { randDist := PMF.pure ()
        enc := fun _ xs _ => if xs.1 then some xs.2 else none
        dec := fun m => m () }
    (cdsOfPSM psm false).IsCorrect P ∧ (cdsOfPSM psm false).IsPrivate P ∧
      (cdsOfPSM psm false).dec (fun _ => true) ((cdsOfPSM psm false).msg (fun _ => true) true ()) =
        true := by
  let P : (Unit → Bool) → Bool := fun x => x ()
  let psm : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Option Bool) Unit (Option Bool) :=
    { randDist := PMF.pure ()
      enc := fun _ xs _ => if xs.1 then some xs.2 else none
      dec := fun m => m () }
  have hcorr : psm.IsCorrect fun xs => if P (fun i => (xs i).1) then some (xs ()).2 else none := by
    refine psm.isCorrect_of_forall _ fun xs _ => ?_
    change (if (xs ()).1 then some (xs ()).2 else none) =
      if (xs ()).1 then some (xs ()).2 else none
    rfl
  have hpriv : psm.IsPerfectlyPrivate
      fun xs => if P (fun i => (xs i).1) then some (xs ()).2 else none := by
    refine ⟨fun y => _root_.PMF.pure (fun _ => y), fun xs => ?_⟩
    simp only [PSMScheme.msgDist, psm, P, _root_.PMF.pure_map]
    rfl
  have hcds := cds_of_psm psm P () false hcorr hpriv
  exact ⟨hcds.1, hcds.2, rfl⟩

/-- Concrete witness connecting `psmOfEncScheme` and `fknAddPSM_alice_perfectlySecret` over
`ZMod 5`. -/
theorem witness_psmOfEncScheme_mod5 :
    (psmOfEncScheme (PMF.uniformOfFintype (ZMod 5)) (fun r m : ZMod 5 => m + r)).IsPerfectlyPrivate
      (fun _ => ()) :=
  (psmOfEncScheme_isPerfectlyPrivate_iff_perfectlySecret (PMF.uniformOfFintype (ZMod 5))
    (fun r m : ZMod 5 => m + r) (fun r c : ZMod 5 => c - r)
    (fun _ _ => add_sub_cancel_right _ _)).mpr (fknAddPSM_alice_perfectlySecret (ZMod 5))

end CslibFrontierTests.Crypto.PSM
