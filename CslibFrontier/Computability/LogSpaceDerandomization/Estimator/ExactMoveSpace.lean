/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorVisitSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop

/-!
# Exact-line cursor leaves with a stored context

The row frame, line exponent, environment, and modulus are stored alongside the cursor and port.
The base edge query reads the original input separately. Both directions test the same terminal
mask at the edge's target. The successful answer is the opposite port, with the new vertex in
the shared cursor. The tour node checks the exact line's clock and its unused second port.

## Main results

* `ExactContext.forward_eq_some_iff` gives the inverse relation for both leaves.
* `ExactContext.linePt_eq_some_iff` connects the forward leaf to the exact line's endpoint.
* `ExactContext.forward_inSpace` and `ExactContext.reverse_inSpace` give workspace linear in the
  stored registers plus logarithmic in the read-only input length.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Complexity.PairedTimeLayerFamily
open Cslib.Probability Cslib.LogSpaceEstimation
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Stored data for the target test of an exact line. -/
structure ExactContext where
  /-- The row's frame, with suffix symbols stored as representatives. -/
  frame : RowFrameData
  /-- The line exponent. -/
  exponent : ℕ
  /-- The stored environment. -/
  env : EnvData 3
  /-- The field modulus. -/
  modulus : ℕ

noncomputable section

/-- Frame the stored frame, binary exponent and environment before the binary modulus. -/
enc_structure encExactContext : ExactContext where
  frame : encRowFrameData, exponent : encNat, env : (encEnvData 3), modulus : encNat

/-- Frame the context before the framed binary cursor and binary port. -/
abbrev encExactRegisters : ExactContext × (ℕ × ℕ) ↪ List Bool :=
  encPair encExactContext (encPair encNat encNat)

/-- Frame the exact-move registers before the read-only input. -/
abbrev encExactQuery {α : Type} (enc : α ↪ List Bool) :
    (ExactContext × (ℕ × ℕ)) × α ↪ List Bool :=
  encPair encExactRegisters enc

end

namespace ExactContext

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
  (m : ℕ) (c : ExactContext) (a : α)

/-- Follow an outgoing port whose target satisfies the stored exact-line mask. -/
@[expose] def forward (x p : ℕ) : Option ℕ × ℕ :=
  F.exactForward (fun _ => c.frame.exactTarget c.modulus m c.exponent c.env) a x p

/-- Follow an incoming port if the current vertex satisfies the stored exact-line mask. -/
@[expose] def reverse (y q : ℕ) : Option ℕ × ℕ :=
  F.exactReverse (fun _ => c.frame.exactTarget c.modulus m c.exponent c.env) a y q

/-- The two leaves recognize the same exact edge with the same stored context. -/
theorem forward_eq_some_iff {x p y q : ℕ} :
    c.forward F m a x p = (some q, y) ↔ c.reverse F m a y q = (some p, x) :=
  F.exactForward_eq_some_iff

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]

open Classical in
/-- At a positive clock and zero second port, the field endpoint agrees with the forward leaf
using the frame and environment representatives and the field modulus. -/
theorem linePt_eq_some_iff (Q : PortSystem B E N) (τ : RowTask P HP) (σ : Environment P 3)
    (hP : F.dim a ≤ P) (k clock : ℕ) (hclock : clock ≠ 0) (p : Fin N) (x y : ZMod P)
    (hb : Q.base x p = F.basePort a P x p.val) :
    Q.linePt τ (.exact k) clock σ x (p, 0) = some y ↔
      ∃ q, (⟨.ofFrame τ.frame, k, ofEnv σ, P⟩ : ExactContext).forward F HP.m a x.val p.val =
        (some q, y.val) := by
  simp only [PortSystem.linePt, ite_eq_right hclock, PortSystem.single, hb,
    PairedTimeLayerFamily.basePort, Option.filter_eq_some_iff, forward,
    F.exactForward_eq_some_iff_baseOut hP, RowFrameData.exactTarget_ofFrame (HP := HP),
    decide_eq_true_eq]
  rcases F.baseOut a P x p.val with _ | ⟨z, q⟩ <;> simp

variable (enc) in
private noncomputable abbrev workspace (x : (ExactContext × (ℕ × ℕ)) × α) : ℕ :=
  (encExactRegisters x.1).length + Nat.log2 (enc x.2).length

private theorem registers_inSpace :
    ComputableInSpace (fun x : (ExactContext × (ℕ × ℕ)) × α => x.1)
      (encExactQuery enc) encExactRegisters (workspace enc) :=
  (ComputableInLogSpace.fst encExactRegisters enc).inSpace_context
    (.of_le fun _ => Nat.le_add_right _ _)

private theorem portQuery_inSpace {f : (ℕ × ℕ) × α → Option (ℕ × ℕ)}
    (hf : ComputableInSpace f (encStoredPortQuery enc) encPortAnswer
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length) :
    ComputableInSpace (fun ((_, reg), a) => f (reg, a))
      (encExactQuery enc) encPortAnswer (workspace enc) := by
  have hquery := ((ComputableInLogSpace.fst encExactRegisters enc).snd').pair
    (ComputableInLogSpace.snd encExactRegisters enc)
  refine hf.comp_logSpace_context (S := fun a => Nat.log2 (enc a).length) hquery
    (.of_le fun ⟨⟨ctx, reg⟩, a⟩ => ?_) (fun _ => le_rfl)
  change (encPair encNat encNat reg).length + Nat.log2 (enc a).length ≤
    (encExactRegisters (ctx, reg)).length + Nat.log2 (enc a).length
  simp only [encExactRegisters, length_encPair]
  omega

private theorem budget_target {v : ((ExactContext × (ℕ × ℕ)) × α) → ℕ}
    (hv : ComputableInSpace v (encExactQuery enc) encNat (workspace enc)) :
    ComputableInSpace (fun ((c, reg), a) =>
      c.frame.exactTarget c.modulus m c.exponent c.env (v ((c, reg), a)))
      (encExactQuery enc) encBool (workspace enc) :=
  let hc := (registers_inSpace (enc := enc)).fst'
  RowFrameData.budget_exactTarget m (encExactContext_frame_budget hc)
    (encExactContext_modulus_budget hc) (encExactContext_exponent_budget hc)
    (encExactContext_env_budget hc) hv

/-- The forward leaf tests the target returned by the outgoing port query in the register budget. -/
theorem forward_inSpace :
    ComputableInSpace (fun ((c, x, p), a) => c.forward F m a x p)
      (encExactQuery enc) encExactMove
      (fun (reg, a) => (encExactRegisters reg).length + Nat.log2 (enc a).length) := by
  have ho := portQuery_inSpace F.outPortNat_inSpace
  have hv := (budget_optionGetD (0, 0) ho).fst'
  refine F.budget_exactForward (registers_inSpace (enc := enc)).snd'.fst' ho (budget_target m hv) ?_
  rintro ⟨⟨ctx, x, p⟩, a⟩ y q h
  change _ = ctx.frame.exactTarget ctx.modulus m ctx.exponent ctx.env y
  simp only [h, Option.getD_some]

/-- The reverse leaf tests the current target in the same register budget. -/
theorem reverse_inSpace :
    ComputableInSpace (fun ((c, y, q), a) => c.reverse F m a y q)
      (encExactQuery enc) encExactMove
      (fun (reg, a) => (encExactRegisters reg).length + Nat.log2 (enc a).length) := by
  have hv := (registers_inSpace (enc := enc)).snd'.fst'
  refine F.budget_exactReverse hv (portQuery_inSpace F.inPortNat_inSpace) ?_
  exact budget_target m hv

end ExactContext

end Matrix.HierarchyParams.H4RankEnvironment
