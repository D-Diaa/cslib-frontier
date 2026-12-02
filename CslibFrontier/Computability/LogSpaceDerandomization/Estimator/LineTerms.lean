/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.WalkTerms

/-!
# The lines of a row as finite sums of terms

Every row of a table of the estimator has few ports, the positions at which it may be nonzero. A
line of a row is a finite sum of terms, each of which has at most two ports: one port of a bin, or
a port of a correction and a port of a bin at its endpoint.

## Main definitions

* `PortSystem`: ports of all tables and of the first matrix.
* `childVertex`: the copy of a vertex with a symbol.
* `PortSystem.linePt`, `PortSystem.lineVal`: the endpoint and the value of a term of a line.

## Main results

* `PortSystem.sparse_line`: a line is the sum of its terms.
* `PortSystem.sparse_prep`: the preparation is the sum of its terms.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation
open scoped BigOperators

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}

variable (HP) in
/-- The copy of a vertex with a symbol. -/
@[expose] def childVertex (j : Fin (HP.m + 1)) (y : ZMod P) : Option (ZMod P) :=
  if y.val * (HP.m + 1) + j.val < P then some ((y.val * (HP.m + 1) + j.val : ℕ) : ZMod P) else none

theorem childVertex_eq_some {j : Fin (HP.m + 1)} {y z : ZMod P} :
    childVertex HP j y = some z ↔
      (if HierarchyBase.symbol HP z = j then some (HierarchyBase.parent HP z) else none) =
        some y := by
  have hm : 0 < HP.m + 1 := Nat.succ_pos _
  have hz : z = ((HierarchyBase.parent HP z).val * (HP.m + 1) + (HierarchyBase.symbol HP z).val :
      ℕ) := by
    rw [parent_val]
    simp only [HierarchyBase.symbol]
    rw [mul_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
  unfold childVertex
  constructor
  · intro h
    split_ifs at h with hlt
    obtain rfl := Option.some.inj h
    have hval : (((y.val * (HP.m + 1) + j.val : ℕ) : ZMod P)).val =
        y.val * (HP.m + 1) + j.val := ZMod.val_natCast_of_lt hlt
    have hs : HierarchyBase.symbol HP ((y.val * (HP.m + 1) + j.val : ℕ) : ZMod P) = j := by
      refine Fin.ext ?_
      simp only [HierarchyBase.symbol, hval]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [ite_eq_left hs, Option.some.injEq]
    refine ZMod.val_injective P ?_
    rw [parent_val, hval, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
  · intro h
    split_ifs at h with hs
    obtain rfl := Option.some.inj h
    subst hs
    have hlt : (HierarchyBase.parent HP z).val * (HP.m + 1) + (HierarchyBase.symbol HP z).val <
        P := by
      rw [parent_val]
      simp only [HierarchyBase.symbol]
      rw [mul_comm, Nat.div_add_mod]
      exact ZMod.val_lt z
    rw [ite_eq_left hlt, ← hz]

/-- Whether a task has a preparation. -/
@[expose] def RowTask.hasPrep (τ : RowTask P HP) : Bool :=
  match τ.kind, τ.prep with
  | .score _, _ => false
  | _, prep => !prep

/-- Port positions for the tables and the first matrix. Different ports have different positions.
The first matrix is covered from the start. Table coverage is established at individual budgets
by the evaluator's induction. -/
structure PortSystem (B : HierarchyBase HP) (E : ℕ → Estimates P HP) (N : ℕ) where
  /-- The position of a port of a table. -/
  pos : RowTask P HP → ℕ → Environment P 3 → ZMod P → Fin N → Option (ZMod P)
  /-- The position of a port of the first matrix. -/
  base : ZMod P → Fin N → Option (ZMod P)
  pos_inj (τ m σ x p p' y) : pos τ m σ x p = some y → pos τ m σ x p' = some y → p = p'
  base_inj (x p p' y) : base x p = some y → base x p' = some y → p = p'
  base_cover (x y) : B.stage P 0 x y ≠ 0 → ∃ p, base x p = some y

namespace PortSystem

variable {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} (Q : PortSystem B E N)

/-- Every nonzero entry of a table at this budget has a port. -/
@[expose] def CoversRowsAt (m : ℕ) : Prop :=
  ∀ (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P), (E m).row τ σ x y ≠ 0 →
    ∃ p, Q.pos τ m σ x p = some y

/-- The value of a port. -/
@[expose] noncomputable def val (τ : RowTask P HP) (m : ℕ) (σ : Environment P 3) (x : ZMod P)
    (p : Fin N) : ℝ :=
  (Q.pos τ m σ x p).elim 0 ((E m).row τ σ x)

/-- A row is the sum of its ports. -/
theorem sparse_row (τ : RowTask P HP) {m : ℕ} (h : Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) :
    SparseSum (Q.pos τ m σ x) (Q.val τ m σ x) ((E m).row τ σ x) :=
  SparseSum.of_ports (Q.pos_inj τ m σ x) (h τ σ x)

/-- A term with one port, as a term with two ports. -/
@[expose] def single [NeZero N] (pt : Fin N → Option (ZMod P)) (c : Fin N × Fin N) :
    Option (ZMod P) := if c.2 = 0 then pt c.1 else none

omit [Fact P.Prime] in
theorem sparse_single [NeZero N] {pt : Fin N → Option (ZMod P)} {v : Fin N → ℝ}
    {f : ZMod P → ℝ} (h : SparseSum pt v f) : SparseSum (single pt) (fun c => v c.1) f :=
  fun y => by
  rw [h y, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_eq_single 0 fun q hq => by simp [single, hq]]
  simp [single]

variable [NeZero N] (τ : RowTask P HP)

open Classical in
/-- The endpoint of a term of a line. -/
@[expose] noncomputable def linePt : LineIx (Fin (HP.m + 1)) → ℕ → Environment P 3 → ZMod P →
    Fin N × Fin N → Option (ZMod P)
  | .direct k, m, σ, x => single (Q.pos (τ.direct k) m σ x)
  | .product k, m, σ, x =>
    match τ.leftKind with
    | some κ => fun c => ((Q.pos (τ.left κ) m σ x c.1).filter fun z =>
        decide (τ.leftFrame.Y (copyBase P HP) τ.stage σ z)).bind fun z =>
          Q.pos (τ.right k) m σ z c.2
    | none => fun _ => none
  | .copy k i j, m, σ, x => fun c => if HierarchyBase.symbol HP x = i then
      (single (Q.pos (τ.copy k i j) m σ (HierarchyBase.parent HP x)) c).bind (childVertex HP j)
    else none
  | .neg, m, σ, x => single (Q.pos τ.negative m σ x)
  | .exact k, m, σ, x => fun c => if m = 0 then none else
      (single (Q.base x) c).filter fun y =>
        decide (τ.frame.Y (copyBase P HP) (max τ.frame.a k) σ y)
  | .tail, _, _, _ => fun _ => none

open Classical in
/-- The endpoints of one line use only the table ports at that line's clock
and the ports of the first matrix. -/
theorem linePt_congr {E' : ℕ → Estimates P HP} (Q' : PortSystem B E' N)
    (hbase : Q.base = Q'.base) (m : ℕ)
    (hpos : ∀ task, Q.pos task m = Q'.pos task m) (ix : LineIx (Fin (HP.m + 1)))
    (σ : Environment P 3) (x : ZMod P) (c : Fin N × Fin N) :
    Q.linePt τ ix m σ x c = Q'.linePt τ ix m σ x c := by
  cases ix with
  | product k =>
    cases h : τ.leftKind <;> simp only [linePt, h, hpos]
  | direct | copy | neg | exact | tail => simp only [linePt, hbase, hpos]

open Classical in
/-- The value of a term of a line. -/
@[expose] noncomputable def lineVal : LineIx (Fin (HP.m + 1)) → ℕ → Environment P 3 → ZMod P →
    Fin N × Fin N → ℝ
  | .direct k, m, σ, x => fun c => Q.val (τ.direct k) m σ x c.1
  | .product k, m, σ, x =>
    match τ.leftKind with
    | some κ => fun c => midScale P τ.stage *
        (((Q.pos (τ.left κ) m σ x c.1).filter fun z =>
          decide (τ.leftFrame.Y (copyBase P HP) τ.stage σ z)).elim 0 fun z =>
            Q.val (τ.left κ) m σ x c.1 * Q.val (τ.right k) m σ z c.2)
    | none => fun _ => 0
  | .copy k i j, m, σ, x => fun c => copyWeightFn i (maxVec (fun i' =>
      (E m).vec (sourceDetector (τ.copyFrame k i j) (τ.stage - 1) i')) HP.k σ
        (HierarchyBase.parent HP x)) * Q.val (τ.copy k i j) m σ (HierarchyBase.parent HP x) c.1
  | .neg, m, σ, x => fun c => Q.val τ.negative m σ x c.1
  | .exact k, _, _, x => fun c => (Q.base x c.1).elim 0 fun y =>
      binFn HP k (fun _ => 1) (B.stage P 0 x y / rate k)
  | .tail, _, _, _ => fun _ => 0

omit [NeZero N] in
/-- A port of a shaped table has the same bounds as a table entry, including an empty port. -/
theorem val_mem {m : ℕ} (hE : (E m).Shaped) (τ : RowTask P HP) (σ : Environment P 3) (x : ZMod P)
    (i : Fin N) : Q.val τ m σ x i ∈ Set.Icc 0 (tableCap HP) := by
  rw [val]
  cases Q.pos τ m σ x i with
  | none => exact ⟨le_rfl, zero_le_one.trans one_le_tableCap⟩
  | some y => exact (hE.row τ).mem σ x y

omit [NeZero N] in
/-- The nonnegative terms of a shaped line fit in the line cap. -/
theorem lineVal_mem {m : ℕ} (hE : (E m).Shaped) (ix : LineIx (Fin (HP.m + 1)))
    (σ : Environment P 3) (x : ZMod P) (c : Fin N × Fin N) :
    Q.lineVal τ ix m σ x c ∈ Set.Icc 0 (lineCap HP) := by
  classical
  have hz : (0 : ℝ) ∈ Set.Icc 0 (lineCap HP) := ⟨le_rfl, lineCap_nonneg⟩
  have cap {v : ℝ} (h : v ∈ Set.Icc 0 (tableCap HP)) : v ∈ Set.Icc 0 (lineCap HP) :=
    ⟨h.1, h.2.trans tableCap_le_lineCap⟩
  have capped {a v L : ℝ} (ha : a ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 L) :
      a * v ∈ Set.Icc 0 L :=
    ⟨mul_nonneg ha.1 hv.1, (mul_le_mul ha.2 hv.2 hv.1 zero_le_one).trans_eq (one_mul _)⟩
  cases ix with
  | direct k => exact cap (Q.val_mem hE (τ.direct k) σ x c.1)
  | neg => exact cap (Q.val_mem hE τ.negative σ x c.1)
  | tail => exact hz
  | copy k i j =>
    exact capped (copyWeightFn_mem i _) (cap (Q.val_mem hE _ σ _ c.1))
  | exact k =>
    simp only [lineVal]
    cases Q.base x c.1 with
    | none => exact hz
    | some y =>
      obtain ⟨hl, hu⟩ := binFn_mem HP k one_mem (B.stage P 0 x y / rate k)
      exact cap ⟨hl, hu.trans max_le_tableCap⟩
  | product k =>
    simp only [lineVal]
    cases τ.leftKind with
    | none => exact hz
    | some κ =>
      apply capped (midScale_mem τ.stage)
      cases (Q.pos (τ.left κ) m σ x c.1).filter (fun z =>
          decide (τ.leftFrame.Y (copyBase P HP) τ.stage σ z)) with
      | none => exact hz
      | some z =>
        obtain ⟨hℓ₀, hℓ₁⟩ := Q.val_mem hE (τ.left κ) σ x c.1
        obtain ⟨hr₀, hr₁⟩ := Q.val_mem hE (τ.right k) σ z c.2
        have hK : (1 : ℝ) ≤ HP.K := by exact_mod_cast HierarchyBase.K_pos (HP := HP)
        have hcap : 0 ≤ tableCap HP := zero_le_one.trans one_le_tableCap
        exact ⟨mul_nonneg hℓ₀ hr₀, (mul_le_mul hℓ₁ hr₁ hr₀ hcap).trans
          (le_mul_of_one_le_left (mul_nonneg hcap hcap) hK)⟩

/-- **A line is the sum of its terms.** -/
theorem sparse_line {n : ℕ} {ix : LineIx (Fin (HP.m + 1))}
    (hix : ∀ k, ix = .exact k → τ.stage = 0) {m : ℕ} (hcover : Q.CoversRowsAt m)
    (σ : Environment P 3) (x : ZMod P) :
    SparseSum (Q.linePt τ ix m σ x) (Q.lineVal τ ix m σ x) ((lineOf B n E τ ix).est m σ x) := by
  classical
  cases ix with
  | direct k => exact sparse_single (Q.sparse_row _ hcover σ x)
  | neg => exact sparse_single (Q.sparse_row _ hcover σ x)
  | tail => exact SparseSum.zero
  | product k =>
    simp only [linePt, lineVal, lineOf]
    rcases τ.leftKind with _ | κ
    · exact SparseSum.zero
    · have hl := (Q.sparse_row (τ.left κ) hcover σ x).filter
        (τ.leftFrame.Y (copyBase P HP) τ.stage σ)
      have h := (hl.comp fun z => Q.sparse_row (τ.right k) hcover σ z).smul (midScale P τ.stage)
      intro y
      refine Eq.trans ?_ (h y)
      dsimp only [productTable]
      rw [sum_filter]
      congr 1
      exact sum_congr rfl fun z _ => by split_ifs <;> simp
  | copy k i j =>
    have h := (((sparse_single (Q.sparse_row (τ.copy k i j) hcover σ
      (HierarchyBase.parent HP x))).map (e := childVertex HP j) (r := fun z =>
        if HierarchyBase.symbol HP z = j then some (HierarchyBase.parent HP z) else none)
          fun y z => childVertex_eq_some).smul (copyWeightFn i (maxVec (fun i' =>
            (E m).vec (sourceDetector (τ.copyFrame k i j) (τ.stage - 1) i')) HP.k σ
              (HierarchyBase.parent HP x)))).ite (HierarchyBase.symbol HP x = i)
    intro y
    refine Eq.trans ?_ (h y)
    dsimp only [lineOf, copyTable]
    by_cases hx : HierarchyBase.symbol HP x = i <;>
      by_cases hy : HierarchyBase.symbol HP y = j <;> simp [hx, hy]
  | exact k =>
    have h0 := hix k rfl
    have hbase : SparseSum (Q.base x) (fun p => (Q.base x p).elim 0 fun y =>
        binFn HP k (fun _ => 1) (B.stage P 0 x y / rate k))
        (fun y => binFn HP k (fun _ => 1) (B.stage P 0 x y / rate k)) :=
      SparseSum.of_ports (Q.base_inj x) fun y hy => Q.base_cover x y fun h => hy (by
        rw [h, zero_div]
        exact binFn_zero HP k _ (by norm_num))
    have h := ((sparse_single hbase).filter
      (τ.frame.Y (copyBase P HP) (max τ.frame.a k) σ))
    intro y
    by_cases hm : m = 0
    · simp [linePt, lineOf, hm]
    · simp only [linePt, lineVal, lineOf, hm, ↓reduceIte]
      refine Eq.trans ?_ (h y)
      simp only [exactTable, h0]

/-- **The preparation is the sum of its terms.** -/
theorem sparse_prep {m : ℕ} (h : Q.CoversRowsAt m) (σ : Environment P 3) (x : ZMod P) :
    SparseSum (fun c => if τ.hasPrep then single (Q.pos τ.preparation m σ x) c else none)
      (fun c => Q.val τ.preparation m σ x c.1) (prepEst E τ m σ x) := by
  have h1 := sparse_single (Q.sparse_row τ.preparation h σ x)
  intro y
  have h1' := h1 y
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> first
    | simpa only [RowTask.hasPrep, prepEst, Bool.not_false, ↓reduceIte] using h1'
    | simp only [RowTask.hasPrep, prepEst, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Pi.zero_apply, reduceCtorEq, sum_const_zero]

end PortSystem

end Matrix.HierarchyParams.H4RankEnvironment
