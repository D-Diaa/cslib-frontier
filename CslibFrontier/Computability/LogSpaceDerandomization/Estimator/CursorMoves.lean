/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BasePortSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VertexSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop

/-!
# Reversible cursor moves for estimator tours

The exact-line leaf moves along a base edge and returns its opposite port. Its target test
is supplied by the caller, which also supplies the line's clock and second-port checks.
The copy leaves remove the source symbol when entering the inner path and append the
target symbol when completing it. Reversal uses the same leaves with the respective symbols.

The updated vertex is shared state. Exact moves answer with a bounded port on success,
and copy moves answer with a success bit. A failed move preserves the shared state,
as required by the step and predecessor calls of a predecessor tour.

## Main results

* `Cslib.Complexity.PairedTimeLayerFamily.exactForward_eq_some_iff` identifies the same edge
  from either end. The space bounds use the stored base-port queries and an explicit certificate
  for the target test.
* `copyEnter_eq_true_iff_copyComplete` relates the copy leaves in both directions. The copy
  space bounds use the encoded representatives and symbols in the common input budget.
-/

public section

namespace Cslib.Complexity.PairedTimeLayerFamily

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)

/-- The optional binary opposite port is framed before the binary shared cursor. -/
abbrev encExactMove : Option ℕ × ℕ ↪ List Bool := encPair (encOption encNat) encNat

private def commitPort (x : ℕ) (o : Option (ℕ × ℕ)) : Option ℕ × ℕ :=
  o.elim (none, x) fun (y, q) => (some q, y)

private theorem commitPort_eq_some {x y q : ℕ} {o : Option (ℕ × ℕ)} :
    commitPort x o = (some q, y) ↔ o = some (y, q) := by
  rcases o with _ | ⟨v, p⟩ <;> simp [commitPort, and_comm]

private theorem commitPort_of_none {x : ℕ} {o : Option (ℕ × ℕ)}
    (h : (commitPort x o).1 = none) : commitPort x o = (none, x) := by
  rcases o with _ | ⟨y, q⟩ <;> simp_all [commitPort]

/-- Move through an outgoing base port if its target passes the exact-line test. -/
def exactForward (allow : α → ℕ → Bool) (a : α) (x p : ℕ) : Option ℕ × ℕ :=
  commitPort x ((F.outPortNat a x p).filter fun yq => allow a yq.1)

/-- Move through an incoming base port if the current vertex passes the exact-line target test. -/
def exactReverse (allow : α → ℕ → Bool) (a : α) (y q : ℕ) : Option ℕ × ℕ :=
  commitPort y ((F.inPortNat a y q).filter fun _ => allow a y)

variable {F} {allow : α → ℕ → Bool} {a : α} {x y p q : ℕ}

/-- A forward move succeeds exactly when the outgoing port exists and its target passes. -/
theorem exactForward_eq_some :
    F.exactForward allow a x p = (some q, y) ↔
      F.outPortNat a x p = some (y, q) ∧ allow a y = true := by
  rw [exactForward, commitPort_eq_some, Option.filter_eq_some_iff]

/-- A successful exact move and its reverse recognize the same edge with the same target test. -/
theorem exactForward_eq_some_iff :
    F.exactForward allow a x p = (some q, y) ↔
      F.exactReverse allow a y q = (some p, x) := by
  rw [exactForward_eq_some, exactReverse, commitPort_eq_some, Option.filter_eq_some_iff,
    F.outPortNat_eq_some_iff a x p y q]

/-- A successful forward answer is an incoming port and its cursor lies in the base matrix. -/
theorem exactForward_bounds (h : F.exactForward allow a x p = (some q, y)) :
    y < F.dim a ∧ q < F.dIn :=
  (F.bounds_of_outPortNat_eq_some a (exactForward_eq_some.mp h).1).2.2

/-- A successful reverse answer is an outgoing port and its cursor lies in the base matrix. -/
theorem exactReverse_bounds (h : F.exactReverse allow a y q = (some p, x)) :
    x < F.dim a ∧ p < 2 := by
  obtain ⟨hx, hp, -, -⟩ := F.bounds_of_outPortNat_eq_some a
    (exactForward_eq_some.mp (exactForward_eq_some_iff.mpr h)).1
  exact ⟨hx, hp⟩

/-- A forward rejection leaves the cursor at the source. -/
theorem exactForward_of_none (h : (F.exactForward allow a x p).1 = none) :
    F.exactForward allow a x p = (none, x) :=
  commitPort_of_none h

/-- A reverse rejection leaves the cursor at the target. -/
theorem exactReverse_of_none (h : (F.exactReverse allow a y q).1 = none) :
    F.exactReverse allow a y q = (none, y) :=
  commitPort_of_none h

/-- Agreement with the field-valued base port and the target test of the exact line.
The caller identifies the line's base port with `F.basePort` and supplies its Boolean test. -/
theorem exactForward_eq_some_iff_baseOut {P : ℕ} [Fact P.Prime] (hP : F.dim a ≤ P)
    (u v : ZMod P) (p q : ℕ) :
    F.exactForward allow a u.val p = (some q, v.val) ↔
      F.baseOut a P u p = some (v, q) ∧ allow a v.val = true := by
  rw [exactForward_eq_some, ← F.baseOut_map_val hP u p]
  simp only [Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨w, r, hw, hv, rfl⟩, ha⟩
    have hwv := ZMod.val_injective P hv
    subst w
    exact ⟨hw, ha⟩
  · rintro ⟨hw, ha⟩
    exact ⟨⟨v, q, hw, rfl, rfl⟩, ha⟩

private theorem budget_commitPort {γ : Type} {encG : γ ↪ List Bool} {S : γ → ℕ}
    {v : γ → ℕ} {o : γ → Option (ℕ × ℕ)}
    (hv : ComputableInSpace v encG encNat S)
    (ho : ComputableInSpace o encG encPortAnswer S) :
    ComputableInSpace (fun x => commitPort (v x) (o x)) encG encExactMove S := by
  have hp := snd encNat (encPair encNat encNat)
  exact budget_comp_linear (optionElimSnd
    (budget_prod (budget_const (encB := encOption encNat) none) (budget_id (.refl _)))
    (budget_prod (budget_optionSome hp.snd') hp.fst')) (budget_prod hv ho)

private theorem storedCursor_inSpace :
    ComputableInSpace (fun x : (ℕ × ℕ) × α => x.1.1) (encStoredPortQuery enc) encNat
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length := by
  have h := (ComputableInLogSpace.fst (encPair encNat encNat) enc).fst'
  refine h.inSpace_context (.of_le fun ⟨⟨x, p⟩, a⟩ => ?_)
  rw [length_encPair]
  omega

private theorem budget_guardedPort {γ : Type} {encG : γ ↪ List Bool} {S : γ → ℕ}
    {v : γ → ℕ} {o : γ → Option (ℕ × ℕ)} {g : γ → Bool} {test : γ → ℕ × ℕ → Bool}
    (hv : ComputableInSpace v encG encNat S)
    (ho : ComputableInSpace o encG encPortAnswer S)
    (hg : ComputableInSpace g encG encBool S)
    (h : ∀ c yq, o c = some yq → g c = test c yq) :
    ComputableInSpace (fun c => commitPort (v c) ((o c).filter (test c))) encG encExactMove S := by
  refine (budget_ite hg (budget_commitPort hv ho)
    (budget_prod (budget_const none) hv)).of_enc_eq ?_
  intro c
  apply congrArg encExactMove
  cases he : o c with
  | none => cases g c <;> rfl
  | some yq => rw [h c yq he, Option.filter_some]; split <;> rfl

/-- The forward leaf fits the stored-port budget given a target test within that budget.
Only inputs with an existing outgoing port need to pass the target to the test. -/
theorem exactForward_inSpace {g : (ℕ × ℕ) × α → Bool}
    (hg : ComputableInSpace g (encStoredPortQuery enc) encBool
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length)
    (h : ∀ a x p y q, F.outPortNat a x p = some (y, q) → g ((x, p), a) = allow a y) :
    ComputableInSpace (fun ((x, p), a) => F.exactForward allow a x p)
      (encStoredPortQuery enc) encExactMove
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length :=
  budget_guardedPort storedCursor_inSpace F.outPortNat_inSpace hg
    (fun ((x, p), a) (y, q) => h a x p y q)

/-- The reverse leaf fits the stored-port budget given a certificate for the target test on
the current vertex. -/
theorem exactReverse_inSpace
    (hallow : ComputableInSpace (fun ((y, _), a) => allow a y)
      (encStoredPortQuery enc) encBool
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length) :
    ComputableInSpace (fun ((y, q), a) => F.exactReverse allow a y q)
      (encStoredPortQuery enc) encExactMove
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length :=
  budget_guardedPort storedCursor_inSpace F.inPortNat_inSpace hallow (fun _ _ _ => rfl)

end Cslib.Complexity.PairedTimeLayerFamily

namespace Matrix.HierarchyParams.H4RankEnvironment

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The success bit is framed before the binary shared cursor. -/
abbrev encCopyMove : Bool × ℕ ↪ List Bool := encPair encBool encNat

/-- Enter a copy line through a specified symbol, or reject and keep the cursor. -/
@[expose] def copyEnter (m : ℕ) (j : Fin (m + 1)) (v : ℕ) : Bool × ℕ :=
  if v % (m + 1) = j.val then (true, v / (m + 1)) else (false, v)

/-- Complete a copy line by appending its specified symbol, or keep the cursor if out of range. -/
@[expose] def copyComplete (m P : ℕ) (j : Fin (m + 1)) (u : ℕ) : Bool × ℕ :=
  (childNat m P u j).elim (false, u) fun v => (true, v)

variable {m P u v : ℕ} {j : Fin (m + 1)}

private theorem copyComplete_eq_true :
    copyComplete m P j u = (true, v) ↔ childNat m P u j = some v := by
  unfold copyComplete
  cases childNat m P u j <;> simp

/-- A copy entry with the wrong symbol preserves the cursor. -/
theorem copyEnter_of_false (h : (copyEnter m j v).1 = false) :
    copyEnter m j v = (false, v) := by
  unfold copyEnter at h ⊢
  split_ifs at h ⊢
  rfl

/-- A copy completion outside the field preserves the cursor. -/
theorem copyComplete_of_false (h : (copyComplete m P j u).1 = false) :
    copyComplete m P j u = (false, u) := by
  unfold copyComplete at h ⊢
  cases he : childNat m P u j <;> simp_all

/-- The parent move never increases the cursor, so it preserves any vertex bound. -/
theorem copyEnter_cursor_le : (copyEnter m j v).2 ≤ v := by
  unfold copyEnter
  split
  · exact Nat.div_le_self _ _
  · exact le_rfl

/-- Copy completion preserves the vertex bound, including at a rejected child. -/
theorem copyComplete_cursor_lt (hu : u < P) : (copyComplete m P j u).2 < P := by
  simp only [copyComplete, childNat]
  split
  · assumption
  · exact hu

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} [Fact P.Prime]

/-- Copy entry tests the source symbol and moves to the parent from the copy line. -/
theorem copyEnter_eq_true_iff (j : Fin (HP.m + 1)) (z w : ZMod P) :
    copyEnter HP.m j z.val = (true, w.val) ↔
      HierarchyBase.symbol HP z = j ∧ HierarchyBase.parent HP z = w := by
  rw [← (ZMod.val_injective P).eq_iff, parent_val, Fin.ext_iff]
  by_cases h : z.val % (HP.m + 1) = j.val <;> simp [copyEnter, HierarchyBase.symbol, h]

/-- Copy completion reaches precisely the field child of the given symbol. -/
theorem copyComplete_eq_true_iff (j : Fin (HP.m + 1)) (w z : ZMod P) :
    copyComplete HP.m P j w.val = (true, z.val) ↔ childVertex HP j w = some z := by
  rw [copyComplete_eq_true, ← childVertex_map_val]
  simp [(ZMod.val_injective P).eq_iff]

/-- The two copy leaves are inverse at the same symbol. For a copy line this applies once to
the source symbol at entry and independently to the target symbol at completion. -/
theorem copyEnter_eq_true_iff_copyComplete (j : Fin (HP.m + 1)) (z w : ZMod P) :
    copyEnter HP.m j z.val = (true, w.val) ↔ copyComplete HP.m P j w.val = (true, z.val) := by
  rw [copyEnter_eq_true_iff, copyComplete_eq_true_iff, childVertex_eq_some]
  by_cases h : HierarchyBase.symbol HP z = j <;> simp [h]

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}

/-- Entering through a stored symbol fits the common register budget. -/
theorem budget_copyEnter (m : ℕ) {v : α → ℕ} {j : α → Fin (m + 1)}
    (hv : ComputableInSpace v enc encNat S)
    (hj : ComputableInSpace j enc (encFinite (Fin (m + 1))) S) :
    ComputableInSpace (fun x => copyEnter m (j x) (v x)) enc encCopyMove S := by
  have hradix := budget_const (encIn := enc) (encB := encNat) (Bs := S) (m + 1)
  simpa only [copyEnter, decide_eq_true_eq] using
    budget_ite (budget_natEq (budget_natMod hv hradix) (budget_finite Fin.val hj))
      (budget_prod (budget_const (encB := encBool) true) (budget_natDiv hv hradix))
      (budget_prod (budget_const false) hv)

/-- Completing through a stored symbol fits the common register budget, including the range test. -/
theorem budget_copyComplete (m : ℕ) {P u : α → ℕ} {j : α → Fin (m + 1)}
    (hP : ComputableInSpace P enc encNat S) (hu : ComputableInSpace u enc encNat S)
    (hj : ComputableInSpace j enc (encFinite (Fin (m + 1))) S) :
    ComputableInSpace (fun x => copyComplete m (P x) (j x) (u x)) enc encCopyMove S := by
  exact budget_comp_linear (optionElimSnd
    (budget_prod (budget_const (encB := encBool) false) (budget_id (.refl _)))
    (budget_prod (budget_const true) (snd encNat encNat)))
    (budget_prod hu (budget_childNat m hP hu hj))

end Matrix.HierarchyParams.H4RankEnvironment
