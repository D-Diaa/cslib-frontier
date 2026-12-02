/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTermProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Single-port digit requests of a descriptor

After the endpoint check, a preparation, direct or negative descriptor gets its port
value from the one child row used by its visit. The child request inherits its digit
place and source cursor. It needs no copy of the child task or moved environment in
its saved frame, since those fields are reconstructed from the descriptor.

## Main results

* `Desc.singlePortCall_of_pos`: a contributing descriptor selects the expected row port
  at a budget at least the group's slack below its caller.
* `Desc.singlePortDigits_value`: the child supplies the value operand of the descriptor product.
* `run_singlePortDigitProc`: the request returns the corresponding digit and preserves
  the state when the child does.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-- The kinds that read a single previous-table port at the current cursor. -/
def DescKind.readsSinglePort {S : Type} : DescKind S → Bool
  | .prep | .direct | .neg => true
  | _ => false

@[simp] theorem DescKind.readsSinglePort_iff {S : Type} (kind : DescKind S) :
    kind.readsSinglePort ↔ kind = .prep ∨ kind = .direct ∨ kind = .neg := by
  cases kind <;> simp [DescKind.readsSinglePort]

/-- Reconstruct a single-port value request at the same cursor. The actual endpoint check
is performed by the calling descriptor procedure. -/
noncomputable def Desc.singlePortCall {m : ℕ} (D : Desc m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M d P : ℕ) (σ : EnvData 3) : Option (RowCallData m) :=
  if D.kind.readsSinglePort && D.right % N == 0 then D.firstRowCall p τ rounds N M d P σ else none

/-- The reconstruction runs within the same register budget as the first descriptor call. -/
theorem budget_singlePortCall {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (p : EstimatorParams) (rounds N : ℕ) {D : α → Desc m} {τ : α → RowTaskData m}
    {M d P : α → ℕ} {σ : α → EnvData 3} (hD : ComputableInSpace D enc encDesc S)
    (hτ : ComputableInSpace τ enc encRowTaskData S) (hM : ComputableInSpace M enc encNat S)
    (hd : ComputableInSpace d enc encNat S) (hs : d ≼ S) (hP : ComputableInSpace P enc encNat S)
    (hσ : ComputableInSpace σ enc (encEnvData 3) S)
    {roof : α → ℕ} (hroof : ComputableInSpace roof enc encNat S) :
    ComputableInSpace (fun x =>
      (D x).singlePortCall { p with roof := roof x } (τ x) rounds N (M x) (d x) (P x) (σ x))
      enc (encOption encRowCallData) S := by
  have hk := budget_finite (encC := encBool) DescKind.readsSinglePort (encDesc_kind_budget hD)
  have hright := budget_natMod (encDesc_right_budget hD) (budget_const N)
  have hz := budget_natEq hright (budget_const 0)
  refine (budget_ite (budget_boolAnd hk hz)
    (budget_firstRowCall p rounds N hD hτ hM hd hs hP hσ hroof)
    (budget_const none)).of_enc_eq fun x => ?_
  simp [Desc.singlePortCall]

open Classical in
/-- If a single-port descriptor ends at `y`, its arithmetic value is the value of the
selected child port. The selected call's budget drops by at least the slack. -/
theorem Desc.singlePortCall_of_pos {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) {x y : ZMod P} (hk : D.kind.readsSinglePort)
    (hpos : D.pos Q p τ M d σ x = some y) :
    ∃ (child : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N),
      D.singlePortCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
        some ⟨.ofTask child, clock, ofEnv env, port.val⟩ ∧ clock + d ≤ M ∧
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) = Q.val child clock env x port := by
  unfold Desc.pos at hpos
  split at hpos
  · rename_i hready
    obtain ⟨hpt, -⟩ := Option.filter_eq_some_iff.mp hpos
    have hadm : D.Admissible p τ M d := hready.1
    let k := D.exponent τ.frame.a d
    let clock := D.budget τ.frame.a M d
    let env := D.move τ p.walk M d σ
    let port := (D.ports N).1
    have hs (child : RowTask P HP) (hselect :
        D.kind.firstRowTask (.ofTask τ) HP.k P k = some (.ofTask child))
        (hpt' : PortSystem.single (Q.pos child clock env x) (D.ports N) = some y) :
        D.singlePortCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
          some ⟨.ofTask child, clock, ofEnv env, port.val⟩ := by
      have hright : D.right % N = 0 := by
        unfold PortSystem.single at hpt'
        split at hpt'
        · rename_i hz
          exact congrArg Fin.val hz
        · cases hpt'
      have hguard : (D.kind.readsSinglePort && D.right % N == 0) = true := by simp [hk, hright]
      rw [Desc.singlePortCall, ite_eq_left hguard, D.firstRowCall_of_admissible p τ σ hadm, hselect]
      rfl
    cases hkind : D.kind with
    | prep =>
      have hprep : τ.hasPrep := by
        by_contra hp
        simp [Desc.line, hkind, DescKind.line, PortSystem.termPt, hp] at hpt
      refine ⟨τ.preparation, clock, env, port, hs _ ?_ ?_, hadm.budget_add_slack_le, ?_⟩
      · rw [DescKind.firstRowTask_ofTask]
        simp [hkind, hprep]
      · simpa only [Desc.line, hkind, DescKind.line, PortSystem.termPt, hprep, ↓reduceIte]
          using hpt
      · simp only [Desc.line, hkind, DescKind.line, PortSystem.termVal, clock, env, port]
    | direct =>
      refine ⟨τ.direct k, clock, env, port, hs _ ?_ ?_, hadm.budget_add_slack_le, ?_⟩
      · rw [DescKind.firstRowTask_ofTask, hkind]
        rfl
      · simpa only [Desc.line, hkind, DescKind.line, PortSystem.termPt, PortSystem.linePt]
          using hpt
      · simp only [Desc.line, hkind, DescKind.line, PortSystem.termVal, PortSystem.lineVal,
          clock, env, port, k]
    | neg =>
      refine ⟨τ.negative, clock, env, port, hs _ ?_ ?_, hadm.budget_add_slack_le, ?_⟩
      · rw [DescKind.firstRowTask_ofTask, hkind]
        rfl
      · simpa only [Desc.line, hkind, DescKind.line, PortSystem.termPt, PortSystem.linePt]
          using hpt
      · simp only [Desc.line, hkind, DescKind.line, PortSystem.termVal, PortSystem.lineVal,
          clock, env, port]
    | product | exact | copy => simp [hkind, DescKind.readsSinglePort] at hk
  · cases hpos

/-- The selected child supplies the digit stream, using the zero stream for an empty selection. -/
noncomputable def Desc.singlePortDigits {m : ℕ} (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3)
    (read : RowCallData m → ℕ → Dig) : ℕ → Dig :=
  (D.singlePortCall p τ rounds N M d P σ).elim (fun _ => zeroDig) read

/-- The earlier row's digit stream supplies the value operand of the descriptor product.
The child uses the same port-value unit, and only calls within the smaller budget are needed. -/
theorem Desc.singlePortDigits_value {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) {x y : ZMod P} (hk : D.kind.readsSinglePort)
    (hpos : D.pos Q p τ M d σ x = some y) (c : ℕ) (read : RowCallData HP.m → ℕ → Dig)
    (hread : ∀ (child : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N),
      clock + d ≤ M → (2 : ℝ) ^ c * streamVal (fun t =>
        (read ⟨.ofTask child, clock, ofEnv env, port.val⟩ t).val) = Q.val child clock env x port) :
    (2 : ℝ) ^ c * streamVal (fun t =>
      (D.singlePortDigits p (.ofTask τ) HP.k N M d P (ofEnv σ) read t).val) =
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) := by
  obtain ⟨child, clock, env, port, hcall, hclock, hval⟩ :=
    D.singlePortCall_of_pos Q p τ σ hk hpos
  rw [singlePortDigits, hcall, Option.elim_some, hval]
  exact hread child clock env port hclock

/-- The slot for the row digit is the only request, and the frame is empty. The caller
reconstructs the child task, cursor and place before running the request. -/
noncomputable def singlePortDigitProc : Proc encBool encUnit encDig encDig :=
  (Proc.ask (fun _ => ()) Prod.snd (budget_const ()) (snd encBool encDig)).guard
    zeroDig (budget_id (.refl _))

/-- An empty selection produces zero without invoking the row oracle. -/
theorem run_singlePortDigitProc {S : Type} (enabled : Bool) (oracle : Unit → S → Dig × S)
    (s : S) (digit : Dig) (h : enabled → oracle () s = (digit, s)) :
    (singlePortDigitProc.script enabled).run oracle s =
      (if enabled then digit else zeroDig, s) := by
  rw [singlePortDigitProc, Proc.run_guard]
  cases enabled
  · simp
  · rw [Proc.run_ask, h rfl]
    rfl

/-- Use the reconstructed call as the request's meaning. At a missing child the procedure
returns zero with no requirement on the oracle. -/
theorem Desc.run_singlePortDigits {m : ℕ} {S : Type} (D : Desc m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) (read : RowCallData m → ℕ → Dig)
    (t : ℕ) (oracle : Unit → S → Dig × S) (s : S) :
    let r := D.singlePortCall p τ rounds N M d P σ
    (∀ child, r = some child → oracle () s = (read child t, s)) →
    (singlePortDigitProc.script r.isSome).run oracle s =
      (D.singlePortDigits p τ rounds N M d P σ read t, s) := by
  intro r h
  unfold singlePortDigits
  change (singlePortDigitProc.script r.isSome).run oracle s = (r.elim (fun _ => zeroDig) read t, s)
  cases hr : r with
  | none => exact run_singlePortDigitProc false oracle s zeroDig (by simp)
  | some child => exact run_singlePortDigitProc true oracle s (read child t) (fun _ => h child hr)

/-- The child request uses a frame with no stored bits. -/
theorem singlePortDigitProc_saves {b : Bool} {z : singlePortDigitProc.Z} {q : Unit}
    (h : singlePortDigitProc.Saves b z q) : b ∧ (singlePortDigitProc.enc z).length = 0 := by
  cases b
  · change False at h
    exact h.elim
  · exact ⟨rfl, rfl⟩

end Matrix.HierarchyParams.H4RankEnvironment
