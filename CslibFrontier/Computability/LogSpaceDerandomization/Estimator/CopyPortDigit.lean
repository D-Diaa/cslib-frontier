/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CursorMoves
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyNumExpr
public import CslibFrontier.Computability.StreamArithmetic.NumProc

/-!
# Port digits of a copy descriptor

A contributing copy descriptor reads the earlier row at the parent of its source. At that
parent it also obtains the source detectors used for the copy weight. A primary copy
uses weight one, so its arithmetic expression has no detector leaves.

## Main results

* `Desc.copyCall_of_pos`: the earlier row context and source parent of a contributing copy.
* `copyPortDigits_value`: the normalized product of the copy weight and the earlier port value.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams

open Classical in
/-- A contributing copy enters the parent through the source symbol and reads the first
port of the earlier copy task. -/
theorem Desc.copyCall_of_pos {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) {x y : ZMod P} {i j : Fin (HP.m + 1)} (hk : D.kind = .copy i j)
    (hpos : D.pos Q p τ M d σ x = some y) :
    let k := D.exponent τ.frame.a d
    let clock := D.budget τ.frame.a M d
    let env := D.move τ p.walk M d σ
    let port := (D.ports N).1
    let parent := HierarchyBase.parent HP x
    D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
      some ⟨.ofTask (τ.copy k i j), clock, ofEnv env, port.val⟩ ∧ clock + d ≤ M ∧
      copyEnter HP.m i x.val = (true, parent.val) ∧
      copyComplete HP.m P i parent.val = (true, x.val) ∧
      ∃ z, Q.pos (τ.copy k i j) clock env parent port = some z ∧
        childVertex HP j z = some y := by
  intro k clock env port parent
  unfold Desc.pos at hpos
  split at hpos
  · rename_i hready
    obtain ⟨hpt, -⟩ := Option.filter_eq_some_iff.mp hpos
    have hadm := hready.1
    have hline : D.line τ.frame.a d = some (.copy k i j) := by
      simp only [Desc.line, hk, DescKind.line, k]
    rw [hline, PortSystem.termPt, PortSystem.linePt] at hpt
    have hi : HierarchyBase.symbol HP x = i := by
      by_contra hn
      simp [hn] at hpt
    dsimp only at hpt
    rw [ite_eq_left hi, PortSystem.single] at hpt
    have hzero : (D.ports N).2 = 0 := by
      by_contra hn
      simp [hn] at hpt
    rw [ite_eq_left hzero] at hpt
    have hcall : D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
        some ⟨.ofTask (τ.copy k i j), clock, ofEnv env, port.val⟩ := by
      rw [Desc.firstRowCall_of_admissible _ _ _ _ hadm, DescKind.firstRowTask_ofTask]
      simp only [hk, Option.map_some, k, clock, env, port]
      rfl
    have henter := (copyEnter_eq_true_iff i x parent).mpr ⟨hi, rfl⟩
    exact ⟨hcall, hadm.budget_add_slack_le, henter,
      (copyEnter_eq_true_iff_copyComplete i x parent).mp henter, Option.bind_eq_some_iff.mp hpt⟩
  · cases hpos

/-- The arithmetic operands of the value of one copy port. -/
inductive CopyPortInput where
  /-- The earlier row port at the parent, divided by the common port unit. -/
  | row
  /-- An earlier source detector at the parent, in the unit interval. -/
  | detector (index : ℕ)
  deriving DecidableEq

private def detectorMaxExpr : ℕ → NumExpr CopyPortInput
  | 0 => .const 0 1
  | n + 1 => .maximum (detectorMaxExpr n) (.leaf (.detector n))

/-- The copy port value from the earlier row and the source detectors. The primary copy has
no detector operands. -/
def copyPortExpr (primary : Bool) (rounds : ℕ) : NumExpr CopyPortInput :=
  .mul (.leaf .row) (if primary then .const 1 1 else exprκ 0 (detectorMaxExpr rounds))

private def operand (row : ℕ → Dig) (detector : ℕ → ℕ → Dig) : CopyPortInput → ℕ → Dig
  | .row => row
  | .detector i => detector i

/-- The digits of the normalized copy port value, using the native expression nodes. -/
noncomputable def copyPortDigits (primary : Bool) (rounds : ℕ) (row : ℕ → Dig)
    (detector : ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  NumCtx.dig (operand row detector) ⟨.main (copyPortExpr primary rounds), t, 0⟩

private theorem detectorMaxExpr_spec {P : ℕ} {a : CopyPortInput → ℝ}
    (v : ℕ → Environment P 3 → ZMod P → ℝ) (env : Environment P 3) (z : ZMod P)
    (n : ℕ) (hv : ∀ i < n, a (.detector i) = v i env z ∧ |a (.detector i)| ≤ 1) :
    (detectorMaxExpr n).Valid a ∧ (detectorMaxExpr n).eval a = maxVec v n env z := by
  induction n with
  | zero => norm_num [detectorMaxExpr, NumExpr.Valid, NumExpr.eval, maxVec]
  | succ n ih =>
    obtain ⟨hvalid, hval⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    obtain ⟨h, hb⟩ := hv n (Nat.lt_succ_self n)
    exact ⟨⟨hvalid, hb⟩, by simp only [detectorMaxExpr, NumExpr.eval, hval, h, maxVec]⟩

open Classical in
/-- At the concrete hierarchy parameters, the earlier row and detector digits at the source
parent give the descriptor value. Detector replies are needed only for a nonprimary copy. -/
private theorem copyPortDigits_of_streams {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase concreteParams} {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem B E N) (D : Desc concreteParams.m) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M d : ℕ} (σ : Environment P 3) (x : ZMod P)
    {i j : Fin (concreteParams.m + 1)} (hk : D.kind = .copy i j)
    (c : ℕ) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M d)).Shaped) (row : ℕ → Dig) (detector : ℕ → ℕ → Dig) :
    let k := D.exponent τ.frame.a d
    let clock := D.budget τ.frame.a M d
    let env := D.move τ p.walk M d σ
    let z := HierarchyBase.parent concreteParams x
    let V (i' : ℕ) := (E clock).vec (sourceDetector (τ.copyFrame k i j) (τ.stage - 1) i')
    ((2 : ℝ) ^ c * streamVal (fun t => (row t).val) =
      Q.val (τ.copy k i j) clock env z (D.ports N).1) →
    (i ≠ 0 → ∀ i' < concreteParams.k, (streamVal fun t => (detector i' t).val) = V i' env z) →
    (2 : ℝ) ^ c * streamVal (fun t =>
      (copyPortDigits (decide (i = 0)) concreteParams.k row detector t).val) =
      Q.termVal τ (D.line τ.frame.a d) clock env x (D.ports N) := by
  intro k clock env z V hrow hdet
  let a (b : CopyPortInput) := streamVal fun t => (operand row detector b t).val
  let U : ℝ := 2 ^ c
  have hU : 0 < U := by dsimp only [U]; positivity
  have hrow' : U * a .row = Q.val (τ.copy k i j) clock env z (D.ports N).1 := hrow
  have hrowBound : |a .row| ≤ 1 := by
    obtain ⟨hl, hh⟩ := Q.val_mem hE (τ.copy k i j) env z (D.ports N).1
    have hb : |Q.val (τ.copy k i j) clock env z (D.ports N).1| ≤ U := by
      rw [abs_of_nonneg hl]
      exact hh.trans (tableCap_le_lineCap.trans hcap)
    rw [← hrow', abs_mul, abs_of_pos hU] at hb
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [mul_one] using hb)
  let W : NumExpr CopyPortInput :=
    if i = 0 then .const 1 1 else exprκ 0 (detectorMaxExpr concreteParams.k)
  have hw : W.Valid a ∧ W.eval a = copyWeightFn i (maxVec V concreteParams.k env z) := by
    by_cases hi : i = 0
    · simp [W, hi, NumExpr.Valid, NumExpr.eval, copyWeightFn]
    · have hdet' (l : ℕ) (hl : l < concreteParams.k) :
          a (.detector l) = V l env z ∧ |a (.detector l)| ≤ 1 := by
        have he : a (.detector l) = V l env z := hdet hi l hl
        have hmem : V l env z ∈ Set.Icc 0 1 := hE.vec _ _ _
        rw [he, abs_of_nonneg hmem.1]
        exact ⟨rfl, hmem.2⟩
      obtain ⟨hv, he⟩ := detectorMaxExpr_spec V env z concreteParams.k hdet'
      obtain ⟨hvalid, hval⟩ := exprκ_spec 0 hv
      rw [show W = exprκ 0 (detectorMaxExpr concreteParams.k) from ite_eq_right hi,
        copyWeightFn, ite_eq_right hi]
      exact ⟨hvalid, by simpa only [he, pow_zero, one_mul] using hval⟩
  have hW : (if decide (i = 0) then .const 1 1 else exprκ 0 (detectorMaxExpr concreteParams.k) :
      NumExpr CopyPortInput) = W := by simp [W]
  have hvalid : (copyPortExpr (decide (i = 0)) concreteParams.k).Valid a := by
    rw [copyPortExpr, hW]
    exact ⟨hrowBound, hw.1⟩
  change U * (streamVal fun t => (NumCtx.dig (operand row detector)
    ⟨.main (copyPortExpr (decide (i = 0)) concreteParams.k), t, 0⟩).val) = _
  rw [NumExpr.streamVal_dig _ hvalid, copyPortExpr, hW, NumExpr.eval, NumExpr.eval,
    hw.2, ← mul_assoc, hrow', mul_comm]
  simp only [Desc.line, hk, DescKind.line, PortSystem.termVal, PortSystem.lineVal, k, V, z]

open Classical in
/-- The arithmetic output of a contributing copy represents its port value. The row digit
and all requested detector digits use a smaller budget and the source parent. -/
theorem copyPortDigits_value {P N : ℕ} [Fact P.Prime] [NeZero N]
    {B : HierarchyBase concreteParams} {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem B E N) (D : Desc concreteParams.m) (p : EstimatorParams)
    (τ : RowTask P concreteParams) {M d : ℕ} (σ : Environment P 3) {x y : ZMod P}
    {i j : Fin (concreteParams.m + 1)} (hk : D.kind = .copy i j)
    (hpos : D.pos Q p τ M d σ x = some y) (c : ℕ) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M d)).Shaped)
    (readRow : RowCallData concreteParams.m → ℕ → ℕ → Dig) (readVec : VecCallData → ℕ → ℕ → Dig)
    (hrow : ∀ (task : RowTask P concreteParams) (clock : ℕ) (env : Environment P 3)
      (port : Fin N) (z : ZMod P), clock + d ≤ M → (2 : ℝ) ^ c * streamVal (fun t =>
        (readRow ⟨.ofTask task, clock, ofEnv env, port.val⟩ z.val t).val) =
          Q.val task clock env z port)
    (hvec : i ≠ 0 → ∀ (task : VecTask P) (clock : ℕ) (env : Environment P 3) (z : ZMod P),
      clock + d ≤ M → (streamVal fun t => (readVec ⟨.ofTask task, clock, ofEnv env⟩ z.val t).val) =
        (E clock).vec task env z) :
    let z := HierarchyBase.parent concreteParams x
    ∃ call : RowCallData concreteParams.m,
      D.firstRowCall p (.ofTask τ) concreteParams.k N M d P (ofEnv σ) = some call ∧
      call.clock + d ≤ M ∧ copyEnter concreteParams.m i x.val = (true, z.val) ∧
      copyComplete concreteParams.m P i z.val = (true, x.val) ∧
      (2 : ℝ) ^ c * streamVal (fun t => (copyPortDigits (decide (i = 0)) concreteParams.k
        (readRow call z.val) (fun l => readVec (call.sourceDetectorCall l) z.val) t).val) =
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) := by
  intro z
  let k := D.exponent τ.frame.a d
  let clock := D.budget τ.frame.a M d
  let env := D.move τ p.walk M d σ
  let port := (D.ports N).1
  let child := τ.copy k i j
  let call : RowCallData concreteParams.m := ⟨.ofTask child, clock, ofEnv env, port.val⟩
  obtain ⟨hcall, hclock, henter, hrestore, -⟩ := D.copyCall_of_pos Q p τ σ hk hpos
  refine ⟨call, hcall, hclock, henter, hrestore, ?_⟩
  apply copyPortDigits_of_streams Q D p τ σ x hk c hcap hE
  · exact hrow child clock env port z hclock
  · intro hi l _
    change (streamVal fun t => (readVec (RowCallData.sourceDetectorCall
      (⟨.ofTask child, clock, ofEnv env, port.val⟩ : RowCallData concreteParams.m) l)
      z.val t).val) = _
    rw [RowCallData.sourceDetectorCall_ofTask]
    exact hvec hi (sourceDetector child.frame child.stage l) clock env z hclock

end Matrix.HierarchyParams.H4RankEnvironment
