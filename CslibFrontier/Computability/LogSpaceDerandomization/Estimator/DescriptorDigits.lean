/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorIncrementProc
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RecursiveVisit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.SinglePortDigit

/-!
# The value digits of a descriptor and a row increment

An exact descriptor reads the first matrix. A preparation, direct or negative descriptor uses
one earlier row. A product reads its right port at the midpoint reached by the left port, and
a copy reads its row and detector digits at the source parent. All branches use the same
port-value unit.

The endpoint test handles these same branches and restores the shared cursor.

The signed descriptor procedure multiplies this value by the descriptor's coefficient. Summing
the resulting streams gives the group's row increment in its clamp unit. These statements
specify the digits in terms of earlier row and vector answers for use in the evaluator proof.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Complexity Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.StreamArithmetic Matrix.FourthRootHierarchyParams

/-- Earlier table answers used by a descriptor. The natural cursor is passed separately from
the request, which identifies the task, budget, environment and, for rows, the port. -/
structure DescriptorRead (m : ℕ) where
  /-- Read the position of a row port at the cursor. -/
  position : RowCallData m → ℕ → Option ℕ
  /-- Read a digit of a row port at the cursor in the common port unit. -/
  row : RowCallData m → ℕ → ℕ → Dig
  /-- Read a vector digit at the cursor in the unit interval. -/
  vector : VecCallData → ℕ → ℕ → Dig

/-- Earlier answers agree with the represented rows and vectors at budgets at least
the group slack below the current budget. -/
structure DescriptorRead.Agrees {P N : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {B : HierarchyBase HP}
    {E : ℕ → Estimates P HP}
    (read : DescriptorRead HP.m) (Q : PortSystem B E N) (c M d : ℕ) : Prop where
  position : Q.PositionReadAgrees M d read.position
  row (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N)
      (x : ZMod P) (hclock : clock + d ≤ M) :
    (2 : ℝ) ^ c * streamVal (fun t => (read.row ⟨.ofTask task, clock, ofEnv env, port.val⟩
      x.val t).val) = Q.val task clock env x port
  vector (task : VecTask P) (clock : ℕ) (env : Environment P 3) (x : ZMod P)
      (hclock : clock + d ≤ M) :
    (streamVal fun t => (read.vector ⟨.ofTask task, clock, ofEnv env⟩ x.val t).val) =
      (E clock).vec task env x

/-- Read the value operand of a descriptor after the endpoint test. Product and copy reads
use the midpoint and parent cursor respectively. Missing calls supply the zero stream. -/
noncomputable def Desc.portDigits {α : Type} {enc : α ↪ List Bool} (D : Desc concreteParams.m)
    (F : PairedTimeLayerFamily enc) (a : α) (c : ℕ) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3) (x : ℕ)
    (read : DescriptorRead concreteParams.m) : ℕ → Dig :=
  let first := D.firstRowCall p τ concreteParams.k N M d P σ
  match D.kind with
  | .exact => fun t => F.exactPortDigit a c ⟨x, D.left % N, D.exponent τ.frame.a d, t⟩
  | .prep | .direct | .neg =>
    D.singlePortDigits p τ concreteParams.k N M d P σ (fun call => read.row call x)
  | .product =>
    let operands := do
      let left ← first
      let mid ← read.position left x
      let right ← D.secondRowCall p τ concreteParams.k N M d P σ
      pure (productPortDigits c P τ.stage (read.row left x) (read.row right mid))
    operands.getD (fun _ => zeroDig)
  | .copy i _ =>
    let (ok, parent) := copyEnter concreteParams.m i x
    if ok then first.elim (fun _ => zeroDig) fun call =>
      copyWeightedDigits (decide (i = 0)) concreteParams.k (read.row call parent)
        (fun l => read.vector (call.sourceDetectorCall l) parent)
    else fun _ => zeroDig

variable {α : Type} {enc : α ↪ List Bool} {P N : ℕ} [Fact P.Prime] [NeZero N]
  {F : PairedTimeLayerFamily enc} {a : α}
  {E : ℕ → Estimates P concreteParams}

open Classical in
/-- Each contributing descriptor supplies the correct value operand from the first matrix
or from earlier table answers. -/
theorem Desc.portDigits_value
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (D : Desc concreteParams.m) (p : EstimatorParams) (τ : RowTask P concreteParams)
    {M d c : ℕ} (σ : Environment P 3) {x y : ZMod P}
    (hc : 3 ≤ c) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hE : (E (D.budget τ.frame.a M d)).Shaped) (read : DescriptorRead concreteParams.m)
    (hread : read.Agrees Q c M d) (hpos : D.pos Q p τ M d σ x = some y) :
    (2 : ℝ) ^ c * streamVal (fun t =>
      (D.portDigits F a c p (.ofTask τ) N M d P (ofEnv σ) x.val read t).val) =
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) := by
  have single (hk : D.kind.readsSinglePort) := D.singlePortDigits_value Q p τ σ hk hpos c
    (fun call => read.row call x.val) (fun task clock env port => hread.row task clock env port x)
  cases hk : D.kind with
  | exact =>
    simpa only [Desc.portDigits, hk, RowTaskData.ofTask, RowFrameData.ofFrame, Desc.ports,
      Fin.val_ofNat] using F.exactPortDigit_value Q hP hbase D p τ σ hc hk hpos
  | prep | direct | neg =>
    simpa only [Desc.portDigits, hk] using single (by simp [hk])
  | product =>
    obtain ⟨z, left, right, hl, hr, hz, -, -, -, hv⟩ :=
      productPortDigits_value Q D p τ σ hk hpos c hcap hE read.position read.row
        hread.position hread.row
    simp only [Desc.portDigits, hk, hl, hr, hz, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.getD_some]
    exact hv
  | copy i j =>
    obtain ⟨call, hcall, -, henter, -, hv⟩ :=
      copyPortDigits_value Q D p τ σ hk hpos c hcap hE read.row read.vector hread.row
        (fun _ => hread.vector)
    simpa only [Desc.portDigits, hk, hcall, henter, ↓reduceIte, Option.elim_some] using hv

/-- The endpoint in natural-number registers. Exact visits use the base machine; other
visits use the earlier row positions. -/
noncomputable def Desc.encodedEndpoint (D : Desc concreteParams.m)
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3) (x : ℕ)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ) : Option ℕ :=
  if D.kind = .exact then
    let result := D.exactVisit F a p τ N M d P σ x
    result.1.map fun _ => result.2
  else D.recursiveVisit p τ concreteParams.k N M d P σ position x

/-- Act at a descriptor endpoint. The exact branch applies the action directly at
the base edge's destination. Recursive branches use the restoring port visits. -/
noncomputable def Desc.runEndpointVisit {K : ℕ} {S R : Type} [Fintype R] (fallback : R)
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    (o : DescriptorVisitOracle concreteParams.m K S R) (action : ℕ → S → R × S)
    (s : S) : R × S :=
  if D.kind = .exact then
    let result := D.exactVisit F a p τ N M d P σ (o.cursor s)
    result.1.elim (fallback, s) (fun _ => action result.2 s)
  else D.restoringVisit fallback p τ concreteParams.k N M d P σ o s

/-- Each kind applies the action at the natural-number endpoint, with the original cursor
restored afterward. The exact action is given the endpoint as a temporary argument. -/
theorem Desc.runEndpointVisit_spec {K : ℕ} {S R C : Type} [Fintype R] (fallback : R)
    (D : Desc concreteParams.m) (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P : ℕ) (σ : EnvData 3)
    (o : DescriptorVisitOracle concreteParams.m K S R) (action : ℕ → S → R × S)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (observe : S → C) (act : ℕ → C → R × C)
    (ho : o.Agrees lookup observe fallback act)
    (hact : ∀ y s, let result := action y s
      (result.1, observe result.2) = act y (observe s) ∧ o.cursor result.2 = o.cursor s)
    (s : S) (hcur : o.cursor s < P) :
    let result := D.runEndpointVisit fallback F a p τ N M d P σ o action s
    (result.1, observe result.2) =
      (D.encodedEndpoint F a p τ N M d P σ (o.cursor s) lookup).elim (fallback, observe s)
        (fun y => act y (observe s)) ∧ o.cursor result.2 = o.cursor s := by
  dsimp only
  by_cases hk : D.kind = .exact
  · rcases hv : D.exactVisit F a p τ N M d P σ (o.cursor s) with ⟨_ | token, y⟩
    · simp [Desc.runEndpointVisit, Desc.encodedEndpoint, hk, hv]
    · simpa only [Desc.runEndpointVisit, Desc.encodedEndpoint, hk, hv, ↓reduceIte,
        Option.map_some, Option.elim_some] using hact y s
  · simpa only [Desc.runEndpointVisit, Desc.encodedEndpoint, hk, ↓reduceIte] using
      D.restoringVisit_spec fallback p τ concreteParams.k N M d P σ o lookup observe act ho s
        hcur hk

open Classical in
/-- The natural-number endpoint agrees with the sparse term's endpoint, including rejection. -/
theorem Desc.encodedEndpoint_eq_pos
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (D : Desc concreteParams.m) (p : EstimatorParams) (τ : RowTask P concreteParams)
    {M d : ℕ} (σ : Environment P 3) (x : ZMod P)
    (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (hlookup : Q.PositionReadAgrees M d lookup) :
    D.encodedEndpoint F a p (.ofTask τ) N M d P (ofEnv σ) x.val lookup =
      (D.pos Q p τ M d σ x).map ZMod.val := by
  by_cases hk : D.kind = .exact
  · rw [encodedEndpoint, ite_eq_left hk]
    have hdim : F.dim a ≤ P := (F.size_zero concreteParams a).symm.trans_le hP
    have hs (y : ZMod P) := D.exactVisit_eq_some_iff F a hk p Q τ M d σ x y hdim (hbase x _)
    cases hp : D.pos Q p τ M d σ x with
    | some y =>
      obtain ⟨q, hq⟩ := (hs y).mp hp
      simp only [hq, Option.map_some]
    | none =>
      rcases hv : D.exactVisit F a p (.ofTask τ) N M d P (ofEnv σ) x.val with ⟨_ | q, y⟩
      · rfl
      · have hy := (D.exactVisit_bounds F a p (.ofTask τ) N M d P (ofEnv σ) x.val hv).1
        have hcast : ((y : ZMod P)).val = y := ZMod.val_natCast_of_lt (hy.trans_le hdim)
        have hsome := (hs (y : ZMod P)).mpr ⟨q, by simpa only [hcast] using hv⟩
        rw [hp] at hsome
        cases hsome
  · rw [encodedEndpoint, ite_eq_right hk]
    exact D.recursiveVisit_eq_pos_of_ne_exact Q p τ σ lookup hlookup hk x

/-- The signed contribution computed from the stored descriptor and its earlier answers. -/
noncomputable def Desc.contributionDigits (D : Desc concreteParams.m)
    (F : PairedTimeLayerFamily enc) (a : α) (p : EstimatorParams)
    (τ : RowTaskData concreteParams.m) (N M d P ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (read : DescriptorRead concreteParams.m) : ℕ → Dig :=
  let enabled := decide (D.encodedEndpoint F a p τ N M d P σ x read.position = some y ∧
    ν = D.kind.signal)
  let coefficient t := descriptorScaleDigit ζBits margin (D.scaleQuery P τ.frame.a p.walk M d t)
  fun t => descriptorTermDigit ⟨enabled, D.negativeTerm τ.frame.a d, t⟩ coefficient
    (D.portDigits F a c p τ N M d P σ x read)

open Classical in
/-- The selected descriptor digits sum to the row increment in the current group's clamp unit.
The endpoint and signal comparisons are the guards of the term procedure. -/
theorem descriptorDigits_increment
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams)
    {M j ζBits c margin : ℕ} (σ : Environment P 3) (x y : ZMod P) (ν : Fin 2)
    (hcover : ∀ {m}, m < M → Q.CoversRowsAt m) (hj : j < groups M)
    (hc : 3 ≤ c) (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c)
    (hb : 32 * (scaleCount concreteParams + 1) * lineCap concreteParams ≤ 2 ^ (c + 4 + margin))
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (hE : ∀ m, (E m).Shaped)
    (read : DescriptorRead concreteParams.m) :
    let d := dyadicSlack (groups M) j
    let count := descCount concreteParams.m p.walk N d
    let term (i : ℕ) := (Desc.ofNat concreteParams.m N d i).contributionDigits F a p
      (.ofTask τ) N M d P ζBits c margin (ofEnv σ) x.val y.val ν read
    read.Agrees Q c M d →
      |∑ i ∈ Finset.range count, streamVal (fun t => (term i t).val)| ≤ 1 ∧
      clampRange (c + 4 + margin) M j * streamVal (fun t =>
        (descriptorIncrementDigit concreteParams.m p.walk N d term t).val) =
        rowIncrement τ.frame (copyBase P concreteParams) p.walk p.ζ
          (lineSet p.roof p.pad τ) (lineOf (F.hierarchyBase concreteParams a) p.roof E τ)
          (prepEst E τ) M σ x j y ν := by
  intro d count term hread
  have hζ0 : 0 ≤ p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by
    rw [hζ]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  apply descriptorIncrementDigit_value Q p τ σ x y ν term hcover hj hb hζ0 hζ1 hE
  intro i _
  let D := Desc.ofNat concreteParams.m N d i
  have hend := D.encodedEndpoint_eq_pos Q hP hbase p τ σ x read.position hread.position
  have heq : D.encodedEndpoint F a p (.ofTask τ) N M d P (ofEnv σ) x.val read.position =
      some y.val ↔ D.pos Q p τ M d σ x = some y := by
    rw [hend]
    change Option.map ZMod.val _ = Option.map ZMod.val (some y) ↔ _
    exact (Option.map_injective (ZMod.val_injective P)).eq_iff
  change clampRange (c + 4 + margin) M j * streamVal (fun t =>
    (D.contributionDigits F a p (.ofTask τ) N M d P ζBits c margin
      (ofEnv σ) x.val y.val ν read t).val) =
        if D.pos Q p τ M d σ x = some y then D.val Q p τ M d σ x ν else 0
  simp only [Desc.contributionDigits, heq]
  apply descriptorTermDigit_value Q p τ D ζBits c margin σ x y ν hζ hcap
  · exact fun _ => hE _
  · intro he
    have hpos := (of_decide_eq_true he).1
    exact D.portDigits_value Q hP hbase p τ σ hc hcap (hE _) read hread hpos

end Matrix.HierarchyParams.H4RankEnvironment
