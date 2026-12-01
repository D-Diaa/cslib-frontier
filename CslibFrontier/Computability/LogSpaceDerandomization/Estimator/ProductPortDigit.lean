/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorScale
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit
import Mathlib.Tactic.Ring

/-!
# Port digits of a product descriptor

A contributing product descriptor reads its left port at the source and its right port at
an admitted midpoint. Both reads use the moved environment and the same earlier budget.
The normalized multiplication nodes combine the two streams with the midpoint coefficient
and rescale from the product of the two units to the common port unit.

## Main results

* `Desc.productCalls_of_pos`: the runtime calls and the midpoint of a contributing product.
* `productPortDigits_value`: the resulting stream represents the term of the line.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic

open Classical in
/-- The endpoint proof identifies both runtime calls, the midpoint between them, and the
factorization of the product's value. -/
theorem Desc.productCalls_of_pos {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) {x y : ZMod P} (hk : D.kind = .product)
    (hpos : D.pos Q p τ M d σ x = some y) :
    let k := D.exponent τ.frame.a d
    let clock := D.budget τ.frame.a M d
    let env := D.move τ p.walk M d σ
    let ports := D.ports N
    ∃ (κ : RowKind (Fin (HP.m + 1))) (z : ZMod P),
      D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
        some ⟨.ofTask (τ.left κ), clock, ofEnv env, ports.1.val⟩ ∧
      D.secondRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
        some ⟨.ofTask (τ.right k), clock, ofEnv env, ports.2.val⟩ ∧
      clock + d ≤ M ∧ Q.pos (τ.left κ) clock env x ports.1 = some z ∧
      τ.leftFrame.Y (copyBase P HP) τ.stage env z ∧ Q.pos (τ.right k) clock env z ports.2 = some y ∧
      Q.termVal τ (D.line τ.frame.a d) clock env x ports = midScale P τ.stage *
        (Q.val (τ.left κ) clock env x ports.1 * Q.val (τ.right k) clock env z ports.2) := by
  intro k clock env ports
  unfold Desc.pos at hpos
  split at hpos
  · rename_i hready
    obtain ⟨hpt, -⟩ := Option.filter_eq_some_iff.mp hpos
    have hadm : D.Admissible p τ M d := hready.1
    have hline : D.line τ.frame.a d = some (.product k) := by
      simp only [Desc.line, hk, DescKind.line, k]
    change Q.termPt τ (D.line τ.frame.a d) clock env x ports = some y at hpt
    rw [hline, PortSystem.termPt, PortSystem.linePt] at hpt
    cases hκ : τ.leftKind with
    | none => simp [hκ] at hpt
    | some κ =>
      simp only [hκ] at hpt
      obtain ⟨z, hz, hry⟩ := Option.bind_eq_some_iff.mp hpt
      obtain ⟨hlz, hm⟩ := Option.filter_eq_some_iff.mp hz
      have hfirst : D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
          some ⟨.ofTask (τ.left κ), clock, ofEnv env, ports.1.val⟩ := by
        rw [Desc.firstRowCall_of_admissible _ _ _ _ hadm, DescKind.firstRowTask_ofTask]
        simp [hk, hκ, clock, env, ports, Desc.ports]
      have hsecond : D.secondRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) =
          some ⟨.ofTask (τ.right k), clock, ofEnv env, ports.2.val⟩ := by
        rw [Desc.secondRowCall_of_product _ _ _ _ _ _ _ _ _ hk, hfirst]
        rfl
      refine ⟨κ, z, hfirst, hsecond, hadm.budget_add_slack_le, hlz, of_decide_eq_true hm, hry, ?_⟩
      rw [hline, PortSystem.termVal, PortSystem.lineVal]
      simp only [hκ, hz, Option.elim_some]
  · cases hpos

/-- The input streams of a product line. -/
inductive ProductPortInput where
  /-- The midpoint coefficient in the unit interval. -/
  | midpoint
  /-- The left port value divided by the common port unit. -/
  | left
  /-- The right port value divided by the common port unit. -/
  | right
  deriving DecidableEq

/-- The product of the midpoint factor and two normalized operands. -/
def midpointProductExpr : NumExpr ProductPortInput :=
  .mul (.leaf .midpoint) (.mul (.leaf .left) (.leaf .right))

/-- Multiply the three streams and convert the result back to the common port unit.
The scaling at the root is valid on the product terms of the estimator. -/
def productPortExpr (c : ℕ) : NumExpr ProductPortInput :=
  .add (c + 1) 1 midpointProductExpr (.const 0 1)

private def operand (P l : ℕ) (left right : ℕ → Dig) : ProductPortInput → ℕ → Dig
  | .midpoint => midScaleDigit P l
  | .left => left
  | .right => right

/-- The arithmetic output of the native expression nodes, in the common port unit. -/
noncomputable def productPortDigits (c P l : ℕ) (left right : ℕ → Dig) (t : ℕ) : Dig :=
  NumCtx.dig (operand P l left right) ⟨.main (productPortExpr c), t, 0⟩

/-- The product with the midpoint coefficient, retaining the units of its two operands. -/
noncomputable def midpointProductDigits (P l : ℕ) (left right : ℕ → Dig) (t : ℕ) : Dig :=
  NumCtx.dig (operand P l left right) ⟨.main midpointProductExpr, t, 0⟩

/-- The midpoint coefficient and both operands have magnitude at most one. -/
theorem midpointProductDigits_value (P l : ℕ) [Fact P.Prime] (left right : ℕ → Dig)
    {a b : ℝ} (ha : (streamVal fun t => (left t).val) = a)
    (hb : (streamVal fun t => (right t).val) = b) (haBound : |a| ≤ 1) (hbBound : |b| ≤ 1) :
    (streamVal fun t => (midpointProductDigits P l left right t).val) =
      midScale P l * (a * b) := by
  let f o := streamVal fun t => (operand P l left right o t).val
  have hm : f .midpoint = midScale P l := midScaleDigit_value P l
  have hvalid : midpointProductExpr.Valid f := by
    change |f .midpoint| ≤ 1 ∧ |f .left| ≤ 1 ∧ |f .right| ≤ 1
    rw [hm, abs_of_nonneg (midScale_mem (P := P) l).1, show f .left = a from ha,
      show f .right = b from hb]
    exact ⟨(midScale_mem (P := P) l).2, haBound, hbBound⟩
  unfold midpointProductDigits
  rw [NumExpr.streamVal_dig _ hvalid]
  change f .midpoint * (f .left * f .right) = _
  rw [hm, show f .left = a from ha, show f .right = b from hb]

open Classical in
/-- The product's two earlier reads and midpoint factor give the value operand of the
contributing descriptor. Each earlier read has the same unit as the output. -/
theorem productPortDigits_value {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N M d : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N) (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP)
    (σ : Environment P 3) {x y : ZMod P} (hk : D.kind = .product)
    (hpos : D.pos Q p τ M d σ x = some y) (c : ℕ) (hcap : lineCap HP ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M d)).Shaped)
    (position : RowCallData HP.m → ℕ → Option ℕ)
    (read : RowCallData HP.m → ℕ → ℕ → Dig)
    (hposition : ∀ (child : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N)
      (u : ZMod P), clock + d ≤ M →
        position ⟨.ofTask child, clock, ofEnv env, port.val⟩ u.val =
          (Q.pos child clock env u port).map ZMod.val)
    (hread : ∀ (child : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N)
      (u : ZMod P), clock + d ≤ M → (2 : ℝ) ^ c * streamVal (fun t =>
        (read ⟨.ofTask child, clock, ofEnv env, port.val⟩ u.val t).val) =
          Q.val child clock env u port) :
    ∃ (z : ZMod P) (left right : RowCallData HP.m),
      D.firstRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) = some left ∧
      D.secondRowCall p (.ofTask τ) HP.k N M d P (ofEnv σ) = some right ∧
      position left x.val = some z.val ∧ left.acceptsMidpoint P z.val ∧
      left.clock + d ≤ M ∧ right.clock + d ≤ M ∧
      (2 : ℝ) ^ c * streamVal (fun t =>
        (productPortDigits c P τ.stage (read left x.val) (read right z.val) t).val) =
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) := by
  let k := D.exponent τ.frame.a d
  let clock := D.budget τ.frame.a M d
  let env := D.move τ p.walk M d σ
  let ports := D.ports N
  obtain ⟨κ, z, hl, hr, hclock, hmidpoint, hz, -, hterm⟩ := D.productCalls_of_pos Q p τ σ hk hpos
  let left : RowCallData HP.m := ⟨.ofTask (τ.left κ), clock, ofEnv env, ports.1.val⟩
  let right : RowCallData HP.m := ⟨.ofTask (τ.right k), clock, ofEnv env, ports.2.val⟩
  refine ⟨z, left, right, hl, hr, ?_, ?_, hclock, hclock, ?_⟩
  · change Q.pos (τ.left κ) clock env x ports.1 = some z at hmidpoint
    simpa only [hmidpoint, Option.map_some, left] using
      hposition (τ.left κ) clock env ports.1 x hclock
  · change (⟨.ofTask (τ.left κ), clock, ofEnv env, ports.1.val⟩ : RowCallData HP.m).acceptsMidpoint
      P z.val = true
    rw [RowCallData.acceptsMidpoint_of_left]
    exact hz
  let U : ℝ := 2 ^ c
  let f (i : ProductPortInput) := streamVal fun t => (operand P τ.stage
    (read left x.val) (read right z.val) i t).val
  let term := Q.termVal τ (D.line τ.frame.a d) clock env x ports
  have hU : 0 < U := by dsimp only [U]; positivity
  have hn {a b : ℝ} (he : U * a = b) (hb : |b| ≤ U) : |a| ≤ 1 := by
    rw [← he, abs_mul, abs_of_pos hU] at hb
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [mul_one] using hb)
  have hl' : U * f .left = Q.val (τ.left κ) clock env x ports.1 :=
    hread (τ.left κ) clock env ports.1 x hclock
  have hr' : U * f .right = Q.val (τ.right k) clock env z ports.2 :=
    hread (τ.right k) clock env ports.2 z hclock
  have hm : f .midpoint = midScale P τ.stage := midScaleDigit_value P τ.stage
  have hmemb {a : ℝ} (h : a ∈ Set.Icc 0 (lineCap HP)) : |a| ≤ U := by
    rw [abs_of_nonneg h.1]
    exact h.2.trans hcap
  have hport {a : ℝ} (h : a ∈ Set.Icc 0 (tableCap HP)) : |a| ≤ U :=
    hmemb ⟨h.1, h.2.trans tableCap_le_lineCap⟩
  have hmid : |f .midpoint| ≤ 1 := by
    rw [hm, abs_of_nonneg (midScale_mem (P := P) τ.stage).1]
    exact (midScale_mem (P := P) τ.stage).2
  have hleft := hn hl' (hport (Q.val_mem hE (τ.left κ) env x ports.1))
  have hright := hn hr' (hport (Q.val_mem hE (τ.right k) env z ports.2))
  have heval : (productPortExpr c).eval f = U * (f .midpoint * (f .left * f .right)) := by
    simp only [productPortExpr, midpointProductExpr, NumExpr.eval, U, pow_succ, pow_zero,
      Nat.cast_zero, Nat.cast_one, zero_div, add_zero]
    ring
  have hval : U * (productPortExpr c).eval f = term := by
    rw [heval, hm, show term = _ from hterm, ← hl', ← hr']
    ring
  have hvalid : (productPortExpr c).Valid f := by
    refine ⟨⟨hmid, hleft, hright⟩, ⟨by decide, by decide⟩, le_rfl, ?_⟩
    change |(productPortExpr c).eval f| ≤ 1
    exact hn hval (hmemb (Q.termVal_mem τ hE (D.line τ.frame.a d) env x ports))
  change U * (streamVal fun t => (NumCtx.dig (operand P τ.stage (read left x.val)
    (read right z.val)) ⟨.main (productPortExpr c), t, 0⟩).val) = term
  rw [NumExpr.streamVal_dig _ hvalid]
  exact hval

end Matrix.HierarchyParams.H4RankEnvironment
