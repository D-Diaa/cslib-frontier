/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTour
import all CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactMoveSpace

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

/-- The stored terminal mask can reject an existing edge in both directions. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (ctx : ExactContext) (m : ℕ) {x y p q : ℕ}
    (h : F.outPortNat a x p = some (y, q))
    (hmask : ctx.frame.exactTarget ctx.modulus m ctx.exponent ctx.env y = false) :
    ctx.forward F m a x p = (none, x) ∧ ctx.reverse F m a y q = (none, y) := by
  have hr := (F.outPortNat_eq_some_iff a x p y q).mp h
  simp [ExactContext.forward, ExactContext.reverse, PairedTimeLayerFamily.exactForward,
    PairedTimeLayerFamily.exactReverse, h, hr, hmask, Option.filter_some,
    PairedTimeLayerFamily.commitPort]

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

/-- The field endpoint supplies a token for the stored-context reverse leaf. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (hP : F.dim a ≤ P) (k clock : ℕ) (hclock : clock ≠ 0) (p : Fin N) (x y : ZMod P)
    (hb : Q.base x p = F.basePort a P x p.val)
    (h : Q.linePt τ (.exact k) clock σ x (p, 0) = some y) :
    let ctx : ExactContext := ⟨.ofFrame τ.frame, k, ofEnv σ, P⟩
    ∃ q < F.dIn, ctx.forward F HP.m a x.val p.val = (some q, y.val) ∧
      ctx.reverse F HP.m a y.val q = (some p.val, x.val) := by
  obtain ⟨q, hq⟩ := (ExactContext.linePt_eq_some_iff F a Q τ σ hP k clock hclock p x y hb).mp h
  exact ⟨q, (F.exactForward_bounds hq).2, hq, ExactContext.forward_eq_some_iff F HP.m _ a |>.mp hq⟩

/-- The full descriptor endpoint yields a bounded reverse token after both word checks. -/
example {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
    (hP : F.dim a ≤ P) (D : Desc HP.m) (hkind : D.kind = .exact)
    (p : EstimatorParams) (M d : ℕ) (x y : ZMod P)
    (hb : Q.base x (D.ports N).1 = F.basePort a P x (D.ports N).1.val)
    (h : D.pos Q p τ M d σ x = some y) :
    ∃ q < F.dIn,
      D.exactUnvisit F a p (.ofTask τ) N M d P (ofEnv σ) y.val q =
        (some (D.left % N), x.val) := by
  obtain ⟨q, hq⟩ := (D.exactVisit_eq_some_iff F a hkind p Q τ M d σ x y hP hb).mp h
  exact ⟨q, (D.exactVisit_bounds F a p (.ofTask τ) N M d P (ofEnv σ) x.val hq).2,
    (D.exactUnvisit_eq_some_iff F a p (.ofTask τ) N M d P (ofEnv σ)).mpr ⟨hq, rfl⟩⟩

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

section DescriptorTour

open DescriptorTour Cslib.Probability

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  {m : ℕ} (p : EstimatorParams) (τ : RowTaskData m) (N M d P : ℕ) (σ : EnvData 3)

/-- The first out-of-range incoming port gives no exact predecessor and preserves the cursor. -/
example (i y : ℕ) :
    exactOracle F a p τ N M d P σ (.exactUnvisit i F.dIn) y = (none, y) ∧
      (exactTour F a p τ N M d P σ).pre (y, .exact i F.dIn) .source = none := by
  simp [exactOracle, exactTour, unvisit, Desc.exactUnvisit, moveResult,
    F.inPortNat_eq_none_of_port_ge a y le_rfl]

/-- At the common end, the candidate enumeration stops just before the descriptor count. -/
example (q : ℕ) :
    Candidate.exact (descCount m p.walk N d) q ∉ (exactTour F a p τ N M d P σ).cands .done := by
  simp [exactTour, mem_exactCandidates]

-- Reversing past the first incoming port continues at the previous descriptor.
example : firstCandidate 3 2 false .done = .ask (.exact 2 1) ∧
    nextCandidate 3 2 false .done (.exact 2 0) = .ask (.exact 1 1) := ⟨rfl, rfl⟩

-- The next candidate is absent at the final index and at an invalid port.
example : nextCandidate 3 2 true .done (.exact 2 1) = .exit ∧
    nextCandidate 3 2 true .done (.exact 0 2) = .exit := ⟨rfl, rfl⟩

end DescriptorTour
