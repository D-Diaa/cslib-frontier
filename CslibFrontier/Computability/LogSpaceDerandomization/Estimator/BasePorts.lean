/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Decision

/-!
# The ports of the first matrix

Every row of the first stage has at most two nonzero entries. The port counts give the
corresponding matrix entries after division by two.

## Main definitions

* `Cslib.Complexity.PairedTimeLayerFamily.baseOut`,
  `Cslib.Complexity.PairedTimeLayerFamily.baseIn`: paired ports on the field.
* `Cslib.Complexity.PairedTimeLayerFamily.basePort`: the target of an outgoing port.

## Main results

* `Cslib.Complexity.PairedTimeLayerFamily.baseOut_eq_some_iff`: the ports are mutual inverses.
* `Cslib.Complexity.PairedTimeLayerFamily.basePort_inj`,
  `Cslib.Complexity.PairedTimeLayerFamily.basePort_cover`: the ports cover the nonzero entries.
* `Cslib.Complexity.PairedTimeLayerFamily.stage_basePort`: the entry at a port.
-/

public section

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
  {HP : FourthRootHierarchyParams 16 1 16 32 8} (a : α)

/-- The target vertex and incoming port of an outgoing port, on the field. -/
@[expose] def baseOut (P : ℕ) (x : ZMod P) (p : ℕ) : Option (ZMod P × ℕ) :=
  (F.outPortNat a x.val p).map fun (v, q) => ((v : ZMod P), q)

/-- The source vertex and outgoing port of an incoming port, on the field. -/
@[expose] def baseIn (P : ℕ) (y : ZMod P) (q : ℕ) : Option (ZMod P × ℕ) :=
  (F.inPortNat a y.val q).map fun (u, p) => ((u : ZMod P), p)

/-- The target of an outgoing port, on the field. -/
@[expose] def basePort (P : ℕ) (x : ZMod P) (p : ℕ) : Option (ZMod P) :=
  (F.baseOut a P x p).map Prod.fst

variable {F a} {P : ℕ}

private theorem basePort_eq_outPortNat (x : ZMod P) (p : ℕ) :
    F.basePort a P x p = (F.outPortNat a x.val p).map (fun (v, _) => (v : ZMod P)) := by
  rw [basePort, baseOut, Option.map_map]
  rfl

variable [Fact P.Prime]

/-- The field ports retain the natural-number ports' mutual inversion law. -/
theorem baseOut_eq_some_iff (hP : F.dim a ≤ P) (x y : ZMod P) (p q : ℕ) :
    F.baseOut a P x p = some (y, q) ↔ F.baseIn a P y q = some (x, p) := by
  constructor
  · intro h
    obtain ⟨⟨v, q'⟩, hout, hvq⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hvq
    obtain ⟨-, -, hv, -⟩ := F.bounds_of_outPortNat_eq_some a hout
    unfold baseIn
    rw [ZMod.val_natCast_of_lt (hv.trans_le hP), (F.outPortNat_eq_some_iff a _ _ _ _).1 hout]
    simp
  · intro h
    obtain ⟨⟨u, p'⟩, hin, hup⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hup
    have hout := (F.outPortNat_eq_some_iff a _ _ _ _).2 hin
    obtain ⟨hu, -, -, -⟩ := F.bounds_of_outPortNat_eq_some a hout
    unfold baseOut
    rw [ZMod.val_natCast_of_lt (hu.trans_le hP), hout]
    simp

/-- The entries of the first stage. -/
private theorem stage_zero_eq (hP : (F.hierarchyBase HP a).size 0 ≤ P) (u v : Fin (F.dim a)) :
    (F.hierarchyBase HP a).stage P 0 (u.val : ZMod P) (v.val : ZMod P) = F.matrix a u v := by
  have hsize : (F.hierarchyBase HP a).size 0 = F.dim a := F.size_zero HP a
  let u' : Fin ((F.hierarchyBase HP a).size 0) := Fin.cast hsize.symm u
  let v' : Fin ((F.hierarchyBase HP a).size 0) := Fin.cast hsize.symm v
  have h := congrFun (congrFun (HierarchyBase.stage_eq hP) ((F.hierarchyBase HP a).embed P 0 hP u'))
    ((F.hierarchyBase HP a).embed P 0 hP v')
  rw [extendZero_apply] at h
  unfold HierarchyBase.exact at h
  rw [hierarchy_zero] at h
  exact h

omit [Fact P.Prime] in
/-- Different ports have different targets. -/
theorem basePort_inj (hP : F.dim a ≤ P) {x y : ZMod P} {p p' : ℕ}
    (h : F.basePort a P x p = some y) (h' : F.basePort a P x p' = some y) : p = p' := by
  rw [basePort_eq_outPortNat] at h h'
  obtain ⟨⟨v, q⟩, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨⟨v', q'⟩, hv', he⟩ := Option.map_eq_some_iff.1 h'
  obtain ⟨hx, hp, hvd, -⟩ := F.bounds_of_outPortNat_eq_some a hv
  obtain ⟨-, hp', hvd', -⟩ := F.bounds_of_outPortNat_eq_some a hv'
  have hvv : v' = v := by
    have := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (hvd'.trans_le hP), ZMod.val_natCast_of_lt (hvd.trans_le hP)]
      at this
  subst hvv
  have h₁ := (F.outPort_map_val a ⟨x.val, hx⟩ ⟨p, hp⟩).trans hv
  have h₂ := (F.outPort_map_val a ⟨x.val, hx⟩ ⟨p', hp'⟩).trans hv'
  obtain ⟨⟨w, r⟩, hw, hwe⟩ := Option.map_eq_some_iff.1 h₁
  obtain ⟨⟨w', r'⟩, hw', hwe'⟩ := Option.map_eq_some_iff.1 h₂
  have hww : w = w' := Fin.ext ((Prod.mk.inj hwe).1.trans (Prod.mk.inj hwe').1.symm)
  subst hww
  exact congrArg Fin.val ((F.ports a).outPort_target_injective _ hw hw')

/-- The ports cover the nonzero entries of a row of the first stage. -/
theorem basePort_cover (hP : (F.hierarchyBase HP a).size 0 ≤ P) {x y : ZMod P}
    (h : (F.hierarchyBase HP a).stage P 0 x y ≠ 0) : ∃ p < 2, F.basePort a P x p = some y := by
  have hsize : (F.hierarchyBase HP a).size 0 = F.dim a := F.size_zero HP a
  have hx : x.val < F.dim a := by
    rw [← hsize]
    exact lt_of_not_ge fun hge => h (HierarchyBase.stage_zero_left y hge)
  have hy : y.val < F.dim a := by
    rw [← hsize]
    exact lt_of_not_ge fun hge => h (HierarchyBase.stage_zero_right x hge)
  have he := stage_zero_eq (HP := HP) hP ⟨x.val, hx⟩ ⟨y.val, hy⟩
  simp only [ZMod.natCast_zmod_val] at he
  rw [he] at h
  obtain ⟨p, q, hp⟩ := (F.ports a).exists_outPort_of_ne_zero h
  have hm := F.outPort_map_val a ⟨x.val, hx⟩ p
  rw [hp] at hm
  refine ⟨p.val, p.isLt, ?_⟩
  rw [basePort_eq_outPortNat, ← hm]
  simp

/-- The entry at a port. -/
theorem stage_basePort (hP : (F.hierarchyBase HP a).size 0 ≤ P) {x y : ZMod P} {p : ℕ}
    (h : F.basePort a P x p = some y) :
    (F.hierarchyBase HP a).stage P 0 x y = (F.outCount a x.val p : ℝ) / 2 := by
  rw [basePort_eq_outPortNat] at h
  obtain ⟨⟨v, q⟩, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hx, hp, hvd, -⟩ := F.bounds_of_outPortNat_eq_some a hv
  have he := stage_zero_eq (HP := HP) hP ⟨x.val, hx⟩ ⟨v, hvd⟩
  simp only [ZMod.natCast_zmod_val] at he
  have h₁ := (F.outPort_map_val a ⟨x.val, hx⟩ ⟨p, hp⟩).trans hv
  obtain ⟨⟨w, r⟩, hw, hwe⟩ := Option.map_eq_some_iff.1 h₁
  have hwv : w = ⟨v, hvd⟩ := Fin.ext (Prod.mk.inj hwe).1
  rw [he, ← hwv, ← (F.ports a).outWeight_eq_entry hw, F.outWeight_eq_outCount]

end Cslib.Complexity.PairedTimeLayerFamily
