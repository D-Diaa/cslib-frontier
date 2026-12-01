/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TaskKindSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Stored row tasks of the estimator

A stored task is independent of the prime of the input. Its suffixes hold the natural
representatives of the field elements. Converting a mathematical task preserves its field
semantics. The same-endpoint, copy, and product child tasks can be built within a
common budget.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The data of a row frame. Its suffixes list representatives in the order they are appended. -/
structure RowFrameData where
  /-- The source role. -/
  source : Fin 3
  /-- The terminal role. -/
  terminal : Fin 3
  /-- The source exponent. -/
  u : ℕ
  /-- The terminal exponent. -/
  a : ℕ
  /-- The usage exponent. -/
  t : ℕ
  /-- The source suffix. -/
  ss : List ℕ
  /-- The terminal suffix. -/
  st : List ℕ

noncomputable section

/-- Frame the role codes, the three binary exponents, and the two framed binary suffix lists. -/
enc_structure encRowFrameData : RowFrameData where
  source : (encRole 3), terminal : (encRole 3), u : encNat, a : encNat, t : encNat,
  ss : (encList encNat), st : (encList encNat)

end

namespace RowFrameData

/-- Store a frame, taking the natural representative of every suffix symbol. -/
@[expose] def ofFrame {P : ℕ} (F : RowFrame P 3) : RowFrameData :=
  ⟨F.source, F.terminal, F.u, F.a, F.t, F.ss.map ZMod.val, F.st.map ZMod.val⟩

/-- Interpret the stored frame with distinct roles and a usage exponent covering its terminal. -/
@[expose] def toFrame (P : ℕ) (F : RowFrameData)
    (hne : F.source ≠ F.terminal) (ht : F.a ≤ F.t) : RowFrame P 3 :=
  ⟨F.source, F.terminal, hne, F.u, F.a, F.t, ht, F.ss.map Nat.cast, F.st.map Nat.cast⟩

@[simp] theorem toFrame_ofFrame {P : ℕ} [NeZero P] (F : RowFrame P 3) :
    (ofFrame F).toFrame P F.ne F.usage_le = F := by
  cases F
  simp [toFrame, ofFrame, List.map_map, Function.comp_def]

/-- Change the terminal exponent and extend the usage exponent as for a same-endpoint child. -/
@[expose] def childFrame (F : RowFrameData) (k : ℕ) : RowFrameData :=
  { F with a := k, t := max F.a k }

/-- Compute the larger exponent used by a same-endpoint child or exact line. -/
theorem budget_childUsage {α : Type} {enc : α ↪ List Bool} {S k : α → ℕ}
    {F : α → RowFrameData} (hF : ComputableInSpace F enc encRowFrameData S)
    (hk : ComputableInSpace k enc encNat S) :
    ComputableInSpace (fun x => max (F x).a (k x)) enc encNat S := by
  have ha := encRowFrameData_a_budget hF
  exact (budget_ite (budget_natLt ha hk) hk ha).of_enc_eq fun x => by
    simp only [max_def_lt, decide_eq_true_eq]

private theorem budget_childFrame {α : Type} {enc : α ↪ List Bool} {S k : α → ℕ}
    {F : α → RowFrameData} (hF : ComputableInSpace F enc encRowFrameData S)
    (hk : ComputableInSpace k enc encNat S) :
    ComputableInSpace (fun x => (F x).childFrame (k x)) enc encRowFrameData S :=
  encRowFrameData_mk_budget (encRowFrameData_source_budget hF) (encRowFrameData_terminal_budget hF)
    (encRowFrameData_u_budget hF) hk (budget_childUsage hF hk)
    (encRowFrameData_ss_budget hF) (encRowFrameData_st_budget hF)

end RowFrameData

/-- The stored frame, stage, kind and preparation bit of a row task. -/
structure RowTaskData (m : ℕ) where
  /-- The frame shared with the geometry and environment operations. -/
  frame : RowFrameData
  /-- The hierarchy stage. -/
  stage : ℕ
  /-- The kind of the task. -/
  kind : RowKind (Fin (m + 1))
  /-- Whether this task asks for the preparation. -/
  prep : Bool

noncomputable section
variable {m : ℕ}

/-- Frame the row frame, the binary stage and the tagged kind before the preparation bit. -/
enc_structure encRowTaskData : RowTaskData m where
  frame : encRowFrameData, stage : encNat, kind : (RowKind.encoding m), prep : encBool

end

namespace RowTaskData

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

/-- Store the task with its frame's suffixes represented by natural numbers. -/
@[expose] def ofTask (τ : RowTask P HP) : RowTaskData HP.m :=
  ⟨.ofFrame τ.frame, τ.stage, τ.kind, τ.prep⟩

/-- Interpret a stored task over the input field. -/
@[expose] def toTask (τ : RowTaskData HP.m)
    (hne : τ.frame.source ≠ τ.frame.terminal) (ht : τ.frame.a ≤ τ.frame.t) : RowTask P HP :=
  ⟨τ.frame.toFrame P hne ht, τ.stage, τ.kind, τ.prep⟩

@[simp] theorem toTask_ofTask (τ : RowTask P HP) :
    (ofTask τ).toTask τ.frame.ne τ.frame.usage_le = τ := by
  cases τ
  simp [ofTask, toTask]

variable {m : ℕ}

/-- Request preparation at the same frame and stage. -/
@[expose] def preparation (τ : RowTaskData m) : RowTaskData m :=
  { τ with prep := true }

/-- Request the negative correction of a residual for the given number of correction rounds. -/
@[expose] def negative (τ : RowTaskData m) (rounds : ℕ) : RowTaskData m :=
  ⟨τ.frame.childFrame τ.stage, τ.stage, .corr (rounds - 1), false⟩

/-- The bin at the given exponent with the same endpoints. -/
@[expose] def direct (τ : RowTaskData m) (k : ℕ) : RowTaskData m :=
  ⟨τ.frame.childFrame k, τ.stage, .bin, false⟩

/-- Build the left factor's task. Its terminal is the midpoint with an empty suffix. -/
@[expose] def left (τ : RowTaskData m) (κ : RowKind (Fin (m + 1))) : RowTaskData m :=
  let f := τ.frame
  ⟨{ f with terminal := third f.source f.terminal, a := τ.stage, t := τ.stage, st := [] },
    τ.stage, κ, false⟩

/-- Resolve and construct the left product task when the parent kind has one. -/
@[expose] def resolveLeft (τ : RowTaskData m) (rounds : ℕ) : Option (RowTaskData m) :=
  (τ.kind.leftFactor rounds).map τ.left

/-- Build the right factor's bin task. Its source is the midpoint with an empty suffix. -/
@[expose] def right (τ : RowTaskData m) (k : ℕ) : RowTaskData m :=
  let f := τ.frame.childFrame k
  ⟨{ f with source := third f.source f.terminal, u := τ.stage, ss := [] },
    τ.stage, .bin, false⟩

/-- The bin of the copies of the previous stage. Push each symbol onto the corresponding suffix
using its representative modulo the input prime. -/
@[expose] def copy (τ : RowTaskData m) (P k : ℕ) (i j : Fin (m + 1)) : RowTaskData m :=
  let f := τ.frame.childFrame k
  ⟨{ f with ss := i.val % P :: f.ss, st := j.val % P :: f.st },
    τ.stage - 1, .copyBin j, false⟩

omit [Fact P.Prime] in
theorem ofTask_preparation (τ : RowTask P HP) :
    ofTask τ.preparation = (ofTask τ).preparation := rfl

omit [Fact P.Prime] in
theorem ofTask_negative (τ : RowTask P HP) :
    ofTask τ.negative = (ofTask τ).negative HP.k := rfl

omit [Fact P.Prime] in
theorem ofTask_direct (τ : RowTask P HP) (k : ℕ) :
    ofTask (τ.direct k) = (ofTask τ).direct k := rfl

omit [Fact P.Prime] in
theorem ofTask_left (τ : RowTask P HP) (κ : RowKind (Fin (HP.m + 1))) :
    ofTask (τ.left κ) = (ofTask τ).left κ := rfl

omit [Fact P.Prime] in
theorem ofTask_resolveLeft (τ : RowTask P HP) :
    (τ.leftKind.map τ.left).map ofTask = (ofTask τ).resolveLeft HP.k := by
  rw [Option.map_map]
  rfl

omit [Fact P.Prime] in
theorem ofTask_right (τ : RowTask P HP) (k : ℕ) :
    ofTask (τ.right k) = (ofTask τ).right k := rfl

theorem ofTask_copy (τ : RowTask P HP) (k : ℕ) (i j : Fin (HP.m + 1)) :
    ofTask (τ.copy k i j) = (ofTask τ).copy P k i j := by
  simp [ofTask, RowTask.copy, RowTask.copyFrame, RowTask.childFrame, RowFrameData.childFrame,
    RowFrameData.ofFrame, copy, ZMod.val_natCast]

variable {α : Type} {enc : α ↪ List Bool} {S k : α → ℕ} {τ : α → RowTaskData m}

/-- Set the preparation bit within the budget for the stored task. -/
theorem budget_preparation (hτ : ComputableInSpace τ enc encRowTaskData S) :
    ComputableInSpace (fun x => (τ x).preparation) enc encRowTaskData S :=
  encRowTaskData_mk_budget (encRowTaskData_frame_budget hτ) (encRowTaskData_stage_budget hτ)
    (encRowTaskData_kind_budget hτ) (budget_const true)

/-- Build the residual correction within the budget for the stored task. -/
theorem budget_negative (rounds : ℕ) (hτ : ComputableInSpace τ enc encRowTaskData S) :
    ComputableInSpace (fun x => (τ x).negative rounds) enc encRowTaskData S :=
  let hl := encRowTaskData_stage_budget hτ
  encRowTaskData_mk_budget (RowFrameData.budget_childFrame (encRowTaskData_frame_budget hτ) hl)
    hl (budget_const (.corr (rounds - 1) : RowKind (Fin (m + 1)))) (budget_const false)

/-- Build the same-endpoint child within the budget used for the stored task and exponent. -/
theorem budget_direct (hτ : ComputableInSpace τ enc encRowTaskData S)
    (hk : ComputableInSpace k enc encNat S) :
    ComputableInSpace (fun x => (τ x).direct (k x)) enc encRowTaskData S :=
  encRowTaskData_mk_budget (RowFrameData.budget_childFrame (encRowTaskData_frame_budget hτ) hk)
    (encRowTaskData_stage_budget hτ) (budget_const RowKind.bin) (budget_const false)

private theorem budget_mid {F : α → RowFrameData}
    (hF : ComputableInSpace F enc encRowFrameData S) :
    ComputableInSpace (fun x => third (F x).source (F x).terminal) enc (encRole 3) S :=
  budget_finite (fun (s, t) => third s t)
    (budget_prod (encRowFrameData_source_budget hF) (encRowFrameData_terminal_budget hF))

/-- Build the left product child within the budget for the parent and resolved left kind. -/
theorem budget_left {κ : α → RowKind (Fin (m + 1))}
    (hτ : ComputableInSpace τ enc encRowTaskData S)
    (hκ : ComputableInSpace κ enc (RowKind.encoding m) S) :
    ComputableInSpace (fun x => (τ x).left (κ x)) enc encRowTaskData S :=
  let hf := encRowTaskData_frame_budget hτ
  let hl := encRowTaskData_stage_budget hτ
  encRowTaskData_mk_budget
    (encRowFrameData_mk_budget (encRowFrameData_source_budget hf) (budget_mid hf)
      (encRowFrameData_u_budget hf) hl hl (encRowFrameData_ss_budget hf) (budget_const []))
    hl hκ (budget_const false)

/-- Resolve and build the left product child within the budget for the stored task. -/
theorem budget_resolveLeft (rounds : ℕ) (hτ : ComputableInSpace τ enc encRowTaskData S) :
    ComputableInSpace (fun x => (τ x).resolveLeft rounds) enc (encOption encRowTaskData) S := by
  let ek := RowKind.encoding m
  have hc := budget_comp_linear (RowKind.leftFactor_inSpace m rounds)
    (encRowTaskData_kind_budget hτ)
  have he :=
    optionElimSnd (encP := encRowTaskData) (encA := ek)
      (budget_const (encB := encOption encRowTaskData) none)
      (budget_optionSome (budget_left (fst encRowTaskData ek) (snd encRowTaskData ek)))
  exact (budget_comp_linear he (budget_prod hτ hc)).of_enc_eq fun x => by
    unfold resolveLeft
    cases (τ x).kind.leftFactor rounds <;> rfl

/-- Build the right product child within the budget for the parent and bin exponent. -/
theorem budget_right (hτ : ComputableInSpace τ enc encRowTaskData S)
    (hk : ComputableInSpace k enc encNat S) :
    ComputableInSpace (fun x => (τ x).right (k x)) enc encRowTaskData S := by
  have hf := encRowTaskData_frame_budget hτ
  have hl := encRowTaskData_stage_budget hτ
  have hframe := encRowFrameData_mk_budget (budget_mid hf) (encRowFrameData_terminal_budget hf)
    hl hk (RowFrameData.budget_childUsage hf hk)
    (budget_const (encB := encList encNat) []) (encRowFrameData_st_budget hf)
  exact encRowTaskData_mk_budget hframe hl (budget_const RowKind.bin) (budget_const false)

/-- Build the copy child within the common budget for the stored task, modulus, exponent and
symbols. -/
theorem budget_copy {P : α → ℕ} {i j : α → Fin (m + 1)}
    (hτ : ComputableInSpace τ enc encRowTaskData S) (hP : ComputableInSpace P enc encNat S)
    (hk : ComputableInSpace k enc encNat S)
    (hi : ComputableInSpace i enc (encFinite (Fin (m + 1))) S)
    (hj : ComputableInSpace j enc (encFinite (Fin (m + 1))) S) :
    ComputableInSpace (fun x => (τ x).copy (P x) (k x) (i x) (j x)) enc encRowTaskData S := by
  have hf := encRowTaskData_frame_budget hτ
  have hnew := encRowFrameData_mk_budget (encRowFrameData_source_budget hf)
    (encRowFrameData_terminal_budget hf) (encRowFrameData_u_budget hf) hk
    (RowFrameData.budget_childUsage hf hk)
    (budget_cons (budget_natMod (budget_finite Fin.val hi) hP) (encRowFrameData_ss_budget hf))
    (budget_cons (budget_natMod (budget_finite Fin.val hj) hP) (encRowFrameData_st_budget hf))
  have hkind : ComputableInSpace (fun x => RowKind.copyBin (j x)) enc (RowKind.encoding m) S := by
    exact budget_finite RowKind.copyBin hj
  exact encRowTaskData_mk_budget hnew
    (budget_natSub (encRowTaskData_stage_budget hτ) (budget_const 1)) hkind (budget_const false)

end RowTaskData

end Matrix.HierarchyParams.H4RankEnvironment
