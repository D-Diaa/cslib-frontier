/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves

/-!
# Estimator cursor move checks

The exact-line test is on the target, in either direction. A copy can change the symbol,
and the last block of children can be incomplete.
-/

open Matrix.HierarchyParams.H4RankEnvironment
open Cslib.Complexity Cslib.Complexity.PairedTimeLayerFamily

/-- An exact leaf passes a target-only test and returns the port for the reverse leaf. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    {x y p q : ℕ} (h : F.outPortNat a x p = some (y, q)) :
    F.exactForward (fun _ z => z == y) a x p = (some q, y) ∧
      F.exactReverse (fun _ z => z == y) a y q = (some p, x) := by
  have hf : F.exactForward (fun _ z => z == y) a x p = (some q, y) :=
    exactForward_eq_some.mpr ⟨h, beq_self_eq_true y⟩
  exact ⟨hf, exactForward_eq_some_iff.mp hf⟩

/-- The target test can reject an existing edge in both directions. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    {x y p q : ℕ} (h : F.outPortNat a x p = some (y, q)) :
    F.exactForward (fun _ _ => false) a x p = (none, x) ∧
      F.exactReverse (fun _ _ => false) a y q = (none, y) := by
  have hr := (F.outPortNat_eq_some_iff a x p y q).mp h
  simp [PairedTimeLayerFamily.exactForward, PairedTimeLayerFamily.exactReverse, h, hr,
    Option.filter_some, PairedTimeLayerFamily.commitPort]

/-- A missing port rejects even when the target test permits every vertex. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α) (x y : ℕ) :
    F.exactForward (fun _ _ => true) a x 2 = (none, x) ∧
      F.exactReverse (fun _ _ => true) a y F.dIn = (none, y) := by
  simp [PairedTimeLayerFamily.exactForward, PairedTimeLayerFamily.exactReverse,
    F.outPortNat_eq_none_of_port_ge a x le_rfl, F.inPortNat_eq_none_of_port_ge a y le_rfl,
    PairedTimeLayerFamily.commitPort]

/-- At radix three, enter through digit zero, exit through digit one, and undo each move. -/
example :
    copyEnter 2 0 3 = (true, 1) ∧ copyComplete 2 5 1 1 = (true, 4) ∧
      copyEnter 2 1 4 = (true, 1) ∧ copyComplete 2 5 0 1 = (true, 3) := by
  decide

/-- The wrong entry digit and the child at the modulus both leave the cursor in place. -/
example : copyEnter 2 1 3 = (false, 3) ∧ copyComplete 2 5 2 1 = (false, 1) := by
  decide

section LineTerms

open Matrix Matrix.HierarchyParams Cslib.Probability Cslib.LogSpaceEstimation

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]
  (Q : PortSystem B E N) (τ : RowTask P HP) (σ : Environment P 3)

open Classical in
/-- The guarded forward leaf selects the endpoint of the exact line at a legal single port. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (hP : F.dim a ≤ P) (k m : ℕ) (hm : m ≠ 0) (p : Fin N) (x y : ZMod P)
    (hb : Q.base x p = F.basePort a P x p.val) :
    Q.linePt τ (.exact k) m σ x (p, 0) = some y ↔
      ∃ q, F.exactForward (fun _ z =>
        decide (τ.frame.Y (copyBase P HP) (max τ.frame.a k) σ (z : ZMod P)))
          a x.val p.val = (some q, y.val) := by
  simp only [PortSystem.linePt, ite_eq_right hm, PortSystem.single, hb,
    PairedTimeLayerFamily.basePort, Option.filter_eq_some_iff,
    exactForward_eq_some_iff_baseOut hP, ZMod.natCast_zmod_val, decide_eq_true_eq]
  rcases F.baseOut a P x p.val with _ | ⟨z, q⟩ <;> simp

/-- Entry and completion surround the inner lookup of a copy line at a legal single port. -/
example (k m : ℕ) (i j : Fin (HP.m + 1)) (p : Fin N) (x y : ZMod P) :
    Q.linePt τ (.copy k i j) m σ x (p, 0) = some y ↔
      ∃ u v : ZMod P, copyEnter HP.m i x.val = (true, u.val) ∧
        Q.pos (τ.copy k i j) m σ u p = some v ∧
        copyComplete HP.m P j v.val = (true, y.val) := by
  simp only [PortSystem.linePt, PortSystem.single, copyEnter_eq_true_iff,
    copyComplete_eq_true_iff]
  split_ifs with h
  · rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨v, hv, hy⟩
      exact ⟨HierarchyBase.parent HP x, v, ⟨h, rfl⟩, hv, hy⟩
    · rintro ⟨u, v, ⟨_, rfl⟩, hv, hy⟩
      exact ⟨v, hv, hy⟩
  · simp [h]

end LineTerms
