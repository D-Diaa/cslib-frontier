/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Exact-line cursor leaves with a stored context

The row frame, line exponent, environment, and modulus are stored alongside the cursor and port.
The base edge query reads the original input separately. Both directions test the same terminal
mask at the edge's target. The successful answer is the opposite port, with the new vertex in
the shared cursor. A complete descriptor visit applies the clock and port guards and checks its
word. To undo it, read the incoming port and validate the recovered source with the forward visit.

## Main results

* `ExactContext.forward_eq_some_iff` gives the inverse relation for both leaves.
* `ExactContext.linePt_eq_some_iff` connects the forward leaf to the exact line's endpoint.
* `ExactContext.forward_inSpace` and `ExactContext.reverse_inSpace` give workspace linear in the
  stored registers plus logarithmic in the read-only input length.
* `Desc.exactVisit_eq_some_iff` identifies the endpoint after the descriptor's source and terminal
  word tests around the exact-line move.
* `Desc.exactUnvisit_eq_some_iff` proves that reversing the complete visit recovers its source.
* `exactVisit_inSpace` and `exactUnvisit_inSpace` cover the full visits, including the group slack.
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

namespace Desc

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
  (a : α) {m : ℕ}

private def finishVisit (check : ℕ → Bool) (x : ℕ) (move : Option ℕ × ℕ) :
    Option ℕ × ℕ :=
  if move.1.isSome && check move.2 then move else (none, x)

private theorem finishVisit_eq_some {check : ℕ → Bool} {x q y : ℕ}
    {move : Option ℕ × ℕ} :
    finishVisit check x move = (some q, y) ↔ move = (some q, y) ∧ check y = true := by
  unfold finishVisit
  split_ifs with h
  · constructor
    · rintro rfl
      simp only [Bool.and_eq_true] at h
      exact ⟨rfl, h.2⟩
    · exact And.left
  · refine iff_of_false (by simp) ?_
    rintro ⟨rfl, ht⟩
    exact h (by simp [ht])

/-- Visit an exact descriptor. Check the original environment's terminal word after traversing
the base edge at the moved environment. A failed visit keeps the original cursor. -/
noncomputable def exactVisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) (x : ℕ) : Option ℕ × ℕ :=
  if D.kind = .exact ∧ D.right % N = 0 then
    (D.visitPrelude p τ M d P σ x).elim (none, x) fun visit =>
      if visit.tableBudget = 0 then (none, x) else
        let ctx : ExactContext := ⟨τ.frame, D.exponent τ.frame.a d, visit.environment, P⟩
        finishVisit (τ.frame.terminalFits P m visit.terminalExponent visit.word σ) x
          (ctx.forward F m a x (D.left % N))
  else (none, x)

/-- A rejected exact visit returns the original cursor. -/
theorem exactVisit_of_none (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) (x : ℕ)
    (h : (D.exactVisit F a p τ N M d P σ x).1 = none) :
    D.exactVisit F a p τ N M d P σ x = (none, x) := by
  unfold exactVisit at *
  split_ifs at h ⊢
  · cases hvisit : D.visitPrelude p τ M d P σ x with
    | none => rfl
    | some visit =>
      simp only [hvisit, Option.elim_some] at h ⊢
      split_ifs at h ⊢
      · rfl
      · unfold finishVisit at *
        split_ifs at h ⊢ <;> simp_all
  · rfl

/-- A successful exact visit certifies the exact descriptor kind. -/
theorem exactVisit_kind (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) (x : ℕ) {port y : ℕ}
    (h : D.exactVisit F a p τ N M d P σ x = (some port, y)) : D.kind = .exact := by
  by_contra hn
  simp [exactVisit, hn] at h

/-- A successful exact visit traversed the descriptor's outgoing base port. -/
theorem exactVisit_outPort (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) (x : ℕ) {q y : ℕ}
    (h : D.exactVisit F a p τ N M d P σ x = (some q, y)) :
    F.outPortNat a x (D.left % N) = some (y, q) := by
  unfold exactVisit at h
  split_ifs at h
  · rcases hv : D.visitPrelude p τ M d P σ x with _ | visit
    · simp [hv] at h
    · simp only [hv, Option.elim_some] at h
      split_ifs at h with hc
      · simp at h
      · exact (F.exactForward_eq_some.mp (finishVisit_eq_some.mp h).1).1
  · simp at h

/-- A successful exact visit returns a valid base vertex and a bounded incoming port. -/
theorem exactVisit_bounds (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) (x : ℕ) {q y : ℕ}
    (h : D.exactVisit F a p τ N M d P σ x = (some q, y)) :
    y < F.dim a ∧ q < F.dIn :=
  (F.bounds_of_outPortNat_eq_some a (D.exactVisit_outPort F a p τ N M d P σ x h)).2.2

/-- Undo an exact visit using its incoming port. Recover the candidate source and check the whole
forward descriptor there, so reversal also checks the source word and the clock. -/
noncomputable def exactUnvisit (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) (y q : ℕ) : Option ℕ × ℕ :=
  (F.inPortNat a y q).elim (none, y) fun (x, port) =>
    if D.exactVisit F a p τ N M d P σ x = (some q, y) then (some port, x) else (none, y)

/-- The reverse leaf succeeds exactly on the same descriptor edge and returns its outgoing port. -/
theorem exactUnvisit_eq_some_iff (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) {x y q port : ℕ} :
    D.exactUnvisit F a p τ N M d P σ y q = (some port, x) ↔
      D.exactVisit F a p τ N M d P σ x = (some q, y) ∧ port = D.left % N := by
  constructor
  · intro h
    rcases he : F.inPortNat a y q with _ | ⟨v, w⟩
    · simp [exactUnvisit, he] at h
    · simp only [exactUnvisit, he, Option.elim_some] at h
      split_ifs at h with hvisit
      · obtain ⟨hw, hx⟩ : w = port ∧ v = x := by
          simpa only [Prod.mk.injEq, Option.some.injEq] using h
        subst w
        subst v
        have hs := D.exactVisit_outPort F a p τ N M d P σ x hvisit
        have hr := (F.outPortNat_eq_some_iff a x (D.left % N) y q).mp hs
        rw [hr] at he
        exact ⟨hvisit, (Prod.mk.inj (Option.some.inj he)).2.symm⟩
      · simp at h
  · rintro ⟨hvisit, rfl⟩
    have hs := D.exactVisit_outPort F a p τ N M d P σ x hvisit
    have hr := (F.outPortNat_eq_some_iff a x (D.left % N) y q).mp hs
    simp [exactUnvisit, hr, hvisit]

/-- A rejected reversal keeps the target cursor. -/
theorem exactUnvisit_of_none (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P : ℕ) (σ : EnvData 3) (y q : ℕ)
    (h : (D.exactUnvisit F a p τ N M d P σ y q).1 = none) :
    D.exactUnvisit F a p τ N M d P σ y q = (none, y) := by
  rcases he : F.inPortNat a y q with _ | ⟨x, port⟩
  · simp [exactUnvisit, he]
  · simp only [exactUnvisit, he, Option.elim_some] at h ⊢
    split_ifs at h ⊢
    simp_all

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]

open Classical in
/-- The stored exact visit realizes the endpoint of its descriptor and returns the inverse
port as a token. The base ports must agree with the port system used by the row. -/
theorem exactVisit_eq_some_iff (D : Desc HP.m) (hkind : D.kind = .exact)
    (p : EstimatorParams) (Q : PortSystem B E N) (τ : RowTask P HP) (M d : ℕ)
    (σ : Environment P 3) (x y : ZMod P) (hP : F.dim a ≤ P)
    (hb : Q.base x (D.ports N).1 = F.basePort a P x (D.ports N).1.val) :
    D.pos Q p τ M d σ x = some y ↔
      ∃ q, D.exactVisit F a p (.ofTask τ) N M d P (ofEnv σ) x.val = (some q, y.val) := by
  classical
  by_cases hv : D.Admissible p τ M d ∧
      τ.frame.SourceFits (copyBase P HP) (D.letters p.walk τ.frame.a M d) σ x
  · rw [Desc.pos, ite_eq_left hv, Desc.exactVisit, Desc.visitPrelude_ofTask, ite_eq_left hv]
    simp only [hkind, true_and, Option.elim_some, RowTaskData.ofTask, RowFrameData.ofFrame]
    have hport : D.right % N = 0 ↔ (D.ports N).2 = 0 := by
      rw [← Fin.val_eq_val]
      rfl
    by_cases hr : D.right % N = 0
    · rw [ite_eq_left hr]
      by_cases hc : D.budget τ.frame.a M d = 0
      · simp [Desc.line, hkind, DescKind.line, PortSystem.termPt, PortSystem.linePt, hc]
      · rw [ite_eq_right hc, Option.filter_eq_some_iff]
        simp only [Desc.line, hkind, DescKind.line, PortSystem.termPt, finishVisit_eq_some,
          decide_eq_true_eq]
        change _ ↔ ∃ q, _ ∧ (RowFrameData.ofFrame τ.frame).terminalFits P HP.m
          (DescKind.mask τ.frame (.exact : DescKind (Fin (HP.m + 1))))
          (wordOfNat 3 (D.steps p.walk τ.frame.a M d) D.word) (ofEnv σ) y.val = true
        rw [RowFrameData.terminalFits_ofFrame (HP := HP), exists_and_right]
        have hports : D.ports N = ((D.ports N).1, 0) := Prod.ext rfl (hport.mp hr)
        rw [hports, ← numberedWord, ← Desc.letters]
        exact and_congr_left fun _ =>
          ExactContext.linePt_eq_some_iff F a Q τ _ hP _ _ hc _ x y hb
    · rw [ite_eq_right hr]
      simp [Desc.line, hkind, DescKind.line, PortSystem.termPt, PortSystem.linePt,
        PortSystem.single, (not_congr hport).mp hr]
  · simp [Desc.pos, hv, Desc.exactVisit, Desc.visitPrelude_ofTask]

/-- The full exact visit fits the register budget when the corresponding outgoing port query
fits that budget. This includes both environment tests and restores the cursor on rejection. -/
theorem budget_exactVisit_of_port (p : EstimatorParams) (N : ℕ)
    {γ : Type} {encG : γ ↪ List Bool} {S : γ → ℕ}
    {input : γ → α} {D : γ → Desc m} {τ : γ → RowTaskData m}
    {M d P x roof : γ → ℕ} {σ : γ → EnvData 3}
    (hD : ComputableInSpace D encG encDesc S)
    (hτ : ComputableInSpace τ encG encRowTaskData S)
    (hM : ComputableInSpace M encG encNat S) (hd : ComputableInSpace d encG encNat S)
    (hslack : d ≼ S) (hP : ComputableInSpace P encG encNat S)
    (hσ : ComputableInSpace σ encG (encEnvData 3) S)
    (hx : ComputableInSpace x encG encNat S)
    (hroof : ComputableInSpace roof encG encNat S)
    (hport : ComputableInSpace (fun r => F.outPortNat (input r) (x r) ((D r).left % N))
      encG encPortAnswer S) :
    ComputableInSpace
      (fun r => (D r).exactVisit F (input r) { p with roof := roof r } (τ r) N
        (M r) (d r) (P r) (σ r) (x r))
      encG encExactMove S := by
  let prelude r := (D r).visitPrelude { p with roof := roof r } (τ r) (M r) (d r) (P r) (σ r) (x r)
  let visit r := (prelude r).getD ⟨0, 0, [], default⟩
  have hp : ComputableInSpace prelude encG (encOption encDescVisitData) S :=
    budget_descVisitPrelude p hD hτ hM hd hslack hP hσ hx hroof
  have hv : ComputableInSpace visit encG encDescVisitData S := budget_optionGetD _ hp
  have hf := encRowTaskData_frame_budget hτ
  have hk := budget_descExponent hD (encRowFrameData_a_budget hf) hd
  have henv := encDescVisitData_environment_budget hv
  have htarget := RowFrameData.budget_exactTarget m hf hP hk henv
    (budget_optionGetD (0, 0) hport).fst'
  let allow r y :=
    (τ r).frame.exactTarget (P r) m ((D r).exponent (τ r).frame.a (d r)) (visit r).environment y
  have hmove := F.budget_exactForward (allowAt := allow) hx hport htarget fun r y q he => by
    change allow r ((F.outPortNat (input r) (x r) ((D r).left % N)).getD (0, 0)).1 = allow r y
    rw [he, Option.getD_some]
  have hterm := RowFrameData.budget_terminalFits m hf hP
    (encDescVisitData_terminalExponent_budget hv) (encDescVisitData_word_budget hv) hσ hmove.snd'
  have hfail : ComputableInSpace (fun r => (none, x r)) encG encExactMove S :=
    budget_prod (budget_const none) hx
  have hfinish := budget_ite (budget_boolAnd (budget_optionIsSome hmove.fst') hterm) hmove hfail
  have hexact := budget_finite (encC := encBool)
    (fun κ : DescKind (Fin (m + 1)) => decide (κ = .exact)) (encDesc_kind_budget hD)
  have hsingle := budget_natEq (budget_natMod (encDesc_right_budget hD) (budget_const N))
    (budget_const 0)
  have hclock := budget_natEq (encDescVisitData_tableBudget_budget hv) (budget_const 0)
  have hread := budget_ite (budget_optionIsSome hp) (budget_ite hclock hfail hfinish) hfail
  refine (budget_ite (budget_boolAnd hexact hsingle) hread hfail).of_enc_eq fun r => ?_
  cases he : (D r).visitPrelude { p with roof := roof r } (τ r) (M r) (d r) (P r) (σ r) (x r) <;>
    simp [exactVisit, finishVisit, ExactContext.forward, ← Bool.decide_and, prelude, visit,
      allow, he]

end Desc

/-- The stored registers of an exact descriptor visit. The original input remains read-only. -/
structure ExactVisitRegisters (m : ℕ) where
  /-- The descriptor of the term. -/
  descriptor : Desc m
  /-- The stored row task. -/
  task : RowTaskData m
  /-- The input-dependent upper exponent of a bin. -/
  roof : ℕ
  /-- The parent table's budget. -/
  clock : ℕ
  /-- The slack of the descriptor's group. -/
  slack : ℕ
  /-- The field modulus. -/
  modulus : ℕ
  /-- The original environment for the descriptor's word tests. -/
  environment : EnvData 3
  /-- The current vertex representative. -/
  cursor : ℕ

noncomputable section
variable {m : ℕ}

/-- Frame the descriptor and task, binary roof and clock, unary slack, binary modulus,
and environment before the binary cursor. Unary slack pays for the descriptor word. -/
enc_structure encExactVisitRegisters : ExactVisitRegisters m logspace where
  descriptor : (encDesc (m := m)), task : (encRowTaskData (m := m)), roof : encNat,
  clock : encNat, slack : encUnary, modulus : encNat,
  environment : (encEnvData 3), cursor : encNat

/-- Frame the registers before the read-only input. -/
abbrev encExactVisitQuery {α : Type} (enc : α ↪ List Bool) :
    ExactVisitRegisters m × α ↪ List Bool := encPair encExactVisitRegisters enc

end

private theorem ExactVisitRegisters.slack_le_size {m : ℕ} (r : ExactVisitRegisters m) :
    r.slack ≤ (encExactVisitRegisters r).length := by
  simpa only [encUnary_apply, List.length_replicate] using encExactVisitRegisters_slack_length_le r

/-- The complete exact descriptor leaf uses space linear in the stored registers plus
logarithmic space in the read-only input length. The stored slack is unary. -/
theorem exactVisit_inSpace {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
    {m : ℕ} (p : EstimatorParams) (N : ℕ) :
    ComputableInSpace
      (fun (r, a) => r.descriptor.exactVisit F a { p with roof := r.roof } r.task N
        r.clock r.slack r.modulus
        r.environment r.cursor)
      (encExactVisitQuery (m := m) enc) encExactMove
      (fun (r, a) => (encExactVisitRegisters r).length + Nat.log2 (enc a).length) := by
  let S (v : ExactVisitRegisters m × α) :=
    (encExactVisitRegisters v.1).length + Nat.log2 (enc v.2).length
  have hR : ComputableInSpace Prod.fst (encExactVisitQuery enc) encExactVisitRegisters S :=
    (ComputableInLogSpace.fst encExactVisitRegisters enc).inSpace_context
      (.of_le fun _ => Nat.le_add_right _ _)
  have hD := encExactVisitRegisters_descriptor_budget hR
  have hp := budget_natMod (encDesc_left_budget hD) (budget_const N)
  have hcursor := (encExactVisitRegisters_cursor_logSpace (m := m)).comp
    (ComputableInLogSpace.fst encExactVisitRegisters enc)
  have ho := F.budget_outPortNat_context hcursor
    (.of_le fun v => (encExactVisitRegisters_cursor_length_le v.1).trans
      (Nat.le_add_right _ _)) hp (.refl _)
  exact Desc.budget_exactVisit_of_port F p N hD (encExactVisitRegisters_task_budget hR)
    (encExactVisitRegisters_clock_budget hR)
    (budget_unaryToNat (encExactVisitRegisters_slack_budget hR))
    (.of_le fun v => v.1.slack_le_size.trans (Nat.le_add_right _ _))
    (encExactVisitRegisters_modulus_budget hR)
    (encExactVisitRegisters_environment_budget hR) (encExactVisitRegisters_cursor_budget hR)
    (encExactVisitRegisters_roof_budget hR) ho

section Reverse

variable {m : ℕ}

/-- Frame the visit registers, holding the target cursor here, before the binary incoming port. -/
noncomputable abbrev encExactUnvisitRegisters : ExactVisitRegisters m × ℕ ↪ List Bool :=
  encPair encExactVisitRegisters encNat

/-- Frame the reverse-visit registers before the read-only input. -/
noncomputable abbrev encExactUnvisitQuery {α : Type} (enc : α ↪ List Bool) :
    (ExactVisitRegisters m × ℕ) × α ↪ List Bool := encPair encExactUnvisitRegisters enc

/-- The reverse leaf has the same slack and space charges as the forward leaf, with an additional
register for the incoming port. -/
theorem exactUnvisit_inSpace {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
    (p : EstimatorParams) (N : ℕ) :
    ComputableInSpace
      (fun ((r, q), a) => r.descriptor.exactUnvisit F a { p with roof := r.roof } r.task N
        r.clock r.slack r.modulus
        r.environment r.cursor q)
      (encExactUnvisitQuery (m := m) enc) encExactMove
      (fun (reg, a) => (encExactUnvisitRegisters reg).length + Nat.log2 (enc a).length) := by
  let T (v : (ExactVisitRegisters m × ℕ) × α) :=
    (encExactUnvisitRegisters v.1).length + Nat.log2 (enc v.2).length
  have hregs := ComputableInLogSpace.fst (encExactUnvisitRegisters (m := m)) enc
  have ha := ComputableInLogSpace.snd (encExactUnvisitRegisters (m := m)) enc
  have hr := hregs.fst'
  have hq := hregs.snd'
  have hy := (encExactVisitRegisters_cursor_logSpace (m := m)).comp hr
  have hback₀ : ComputableInSpace (fun ((r, q), a) => F.inPortNat a r.cursor q)
      (encExactUnvisitQuery (m := m) enc) encPortAnswer T := by
    refine F.inPortNat_inSpace.comp_logSpace_context
      (S := fun a => Nat.log2 (enc a).length) ((hy.pair hq).pair ha) (.of_le ?_) (fun _ => le_rfl)
    rintro ⟨⟨r, q⟩, a⟩
    have hc := encExactVisitRegisters_cursor_length_le r
    simp only [Function.comp_apply, encExactUnvisitRegisters, length_encPair]
    omega
  have hsourceLog := (ComputableInLogSpace.fst encNat encNat).comp
    ((ComputableInLogSpace.optionGetD (0, 0)).comp
      (F.computableInLogSpace_inPortNat.comp (ha.pair (hy.pair hq))))
  have hsourceLen := (budget_optionGetD (0, 0) hback₀).fst'.length_le
  have hstored := hregs.inSpace_context (.of_le fun _ => Nat.le_add_right _ _)
  have hR := hstored.fst'
  have hD := encExactVisitRegisters_descriptor_budget hR
  have hp := budget_natMod (encDesc_left_budget hD) (budget_const N)
  have ho := F.budget_outPortNat_context hsourceLog hsourceLen hp (.refl _)
  have hpair := budget_optionGetD (0, 0) hback₀
  have hforward := Desc.budget_exactVisit_of_port F p N hD (encExactVisitRegisters_task_budget hR)
    (encExactVisitRegisters_clock_budget hR)
    (budget_unaryToNat (encExactVisitRegisters_slack_budget hR))
    (.of_le fun v => (v.1.1.slack_le_size.trans
      (length_le_encPair_left encExactVisitRegisters encNat v.1)).trans (Nat.le_add_right _ _))
    (encExactVisitRegisters_modulus_budget hR)
    (encExactVisitRegisters_environment_budget hR) hpair.fst'
    (encExactVisitRegisters_roof_budget hR) ho
  have htarget := encExactVisitRegisters_cursor_budget hR
  have hexpected := budget_prod (budget_optionSome hstored.snd') htarget
  have hagree := budget_decideEq hforward hexpected
  have hsuccess := budget_prod (budget_optionSome hpair.snd') hpair.fst'
  have hfailure := budget_prod (budget_const (encB := encOption encNat) none) htarget
  refine (budget_ite (budget_boolAnd (budget_optionIsSome hback₀) hagree) hsuccess
    hfailure).of_enc_eq ?_
  rintro ⟨⟨r, q⟩, a⟩
  rcases h : F.inPortNat a r.cursor q with _ | ⟨v, w⟩ <;> simp [Desc.exactUnvisit, h]

end Reverse

end Matrix.HierarchyParams.H4RankEnvironment
