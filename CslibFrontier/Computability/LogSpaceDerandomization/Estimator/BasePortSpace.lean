/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BasePorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Stored port queries for the first estimator matrix

The evaluator reads or reverses a base edge with a vertex and a port in its registers. These queries
use logarithmic work space in the input plus linear space in the registers, including the returned
vertex and its reverse port. The natural-number answers agree with the field ports when the first
matrix fits in the field.
-/

public section

namespace Cslib.Complexity.PairedTimeLayerFamily

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)

/-- The framed binary vertex and binary port, framed together before the read-only input. -/
abbrev encStoredPortQuery (enc : α ↪ List Bool) : (ℕ × ℕ) × α ↪ List Bool :=
  encPair (encPair encNat encNat) enc

/-- A tag for absence or presence, then a framed binary vertex followed by its binary port. -/
abbrev encPortAnswer : Option (ℕ × ℕ) ↪ List Bool := encOption (encPair encNat encNat)

private theorem storedPortQuery {β : Type} {encB : β ↪ List Bool} {f : α × ℕ × ℕ → β}
    (hf : ComputableInLogSpace f (encPortQuery enc) encB) :
    ComputableInLogSpace (fun (reg, a) => f (a, reg)) (encStoredPortQuery enc) encB :=
  hf.comp ((ComputableInLogSpace.snd (encPair encNat encNat) enc).pair
    (ComputableInLogSpace.fst (encPair encNat encNat) enc))

private theorem storedPortSpace {f : (ℕ × ℕ) × α → Option (ℕ × ℕ)} {K : ℕ}
    (hf : ComputableInLogSpace f (encStoredPortQuery enc) encPortAnswer)
    (h : ∀ p v q, f p = some (v, q) → v < F.dim p.2 ∧ q < K) :
    ComputableInSpace f (encStoredPortQuery enc) encPortAnswer
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length := by
  refine hf.inSpace_context (BigOLe.trans (.of_le_linear 2 (K + 2) fun p => ?_)
    (BigOLe.trans (F.logSize_le.comp Prod.snd) (.of_le fun p => Nat.le_add_left _ _)))
  cases he : f p with
  | none => simp [encPortAnswer]
  | some vq =>
    obtain ⟨v, q⟩ := vq
    obtain ⟨hv, hq⟩ := h p v q he
    have hvlen := length_encNat_le_of_lt_two_pow (hv.trans_le (F.dim_le_two_pow p.2))
    have hqlen := (length_encNat_le_self q).trans hq.le
    simp only [encPortAnswer, encOption_some, List.length_cons, length_encPair]
    omega

/-- Read an outgoing port from registers and return the target and its incoming port. -/
theorem outPortNat_inSpace :
    ComputableInSpace (fun ((u, p), a) => F.outPortNat a u p) (encStoredPortQuery enc) encPortAnswer
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length := by
  refine F.storedPortSpace (K := F.dIn) (storedPortQuery F.computableInLogSpace_outPortNat) ?_
  intro p v q he
  exact (F.bounds_of_outPortNat_eq_some p.2 he).2.2

/-- Query a computed outgoing port while leaving the long input read-only. Only ports zero and
one can exist, so the common-budget port calculation selects a fixed-port query. -/
theorem budget_outPortNat_context {ρ : Type} {encR : ρ ↪ List Bool} {v : ρ → ℕ}
    {port S : ρ × α → ℕ} (hv : ComputableInLogSpace v encR encNat)
    (hlen : (fun r => (encNat (v r)).length) ≼ fun r => (encR r).length)
    (hp : ComputableInSpace port (encPair encR enc) encNat S)
    (hS : (fun p : ρ × α => (encR p.1).length + Nat.log2 (enc p.2).length) ≼ S) :
    ComputableInSpace (fun p => F.outPortNat p.2 (v p.1) (port p))
      (encPair encR enc) encPortAnswer S := by
  have fixed (k : ℕ) : ComputableInSpace (fun p : ρ × α => F.outPortNat p.2 (v p.1) k)
      (encPair encR enc) encPortAnswer S := by
    have hquery := ((hv.comp (ComputableInLogSpace.fst encR enc)).pair
      (ComputableInLogSpace.const (encMid := encNat) k)).pair
      (ComputableInLogSpace.snd encR enc)
    refine (F.outPortNat_inSpace.comp_logSpace_context
      (S := fun a => Nat.log2 (enc a).length) hquery ?_ (fun _ => le_rfl)).weaken hS
    obtain ⟨C, hC⟩ := hlen
    refine ⟨2 * C + (encNat k).length + 2, fun p => ?_⟩
    simp only [length_encPair]
    have h := hC p.1
    dsimp only at h ⊢
    calc 2 * (encNat (v p.1)).length + 1 + (encNat k).length + Nat.log2 (enc p.2).length
        ≤ (2 * C) * ((encR p.1).length + 1) +
          ((encNat k).length + 2) * (Nat.log2 (enc p.2).length + 1) := by
            rw [Nat.mul_assoc]
            nlinarith
      _ ≤ _ := by
        rw [Nat.add_assoc (2 * C) (encNat k).length 2, Nat.add_mul (2 * C)]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
  have hzero := budget_natEq hp (budget_const 0)
  have hone := budget_natEq hp (budget_const 1)
  refine (budget_ite hzero (fixed 0) (budget_ite hone (fixed 1) (budget_const none))).of_enc_eq
    fun p => ?_
  by_cases h₀ : port p = 0
  · simp [h₀]
  by_cases h₁ : port p = 1
  · simp [h₁]
  have hnone : F.outPortNat p.2 (v p.1) (port p) = none := by
    rcases he : F.outPortNat p.2 (v p.1) (port p) with _ | ⟨y, q⟩
    · rfl
    · obtain ⟨-, hb, -, -⟩ := F.bounds_of_outPortNat_eq_some p.2 he
      omega
  simp [h₀, h₁, hnone]

/-- Read an incoming port from registers and return the source and its outgoing port. -/
theorem inPortNat_inSpace :
    ComputableInSpace (fun ((v, q), a) => F.inPortNat a v q) (encStoredPortQuery enc) encPortAnswer
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length := by
  refine F.storedPortSpace (K := 2) (storedPortQuery F.computableInLogSpace_inPortNat) ?_
  rintro ⟨⟨v, q⟩, a⟩ u p he
  have hout := (F.outPortNat_eq_some_iff a u p v q).mpr he
  obtain ⟨hu, hp, -, -⟩ := F.bounds_of_outPortNat_eq_some a hout
  exact ⟨hu, hp⟩

/-- The outgoing multiplicity is computed from stored registers in the same workspace. -/
theorem outCount_inSpace :
    ComputableInSpace (fun ((u, p), a) => F.outCount a u p) (encStoredPortQuery enc) encNat
      fun (reg, a) => (encPair encNat encNat reg).length + Nat.log2 (enc a).length := by
  refine (storedPortQuery F.computableInLogSpace_outCount).inSpace_context
    (.of_le_linear 0 2 ?_)
  rintro ⟨⟨u, p⟩, a⟩
  simpa only [zero_mul, zero_add] using
    (length_encNat_le_self (F.outCount a u p)).trans (F.outCount_le_two a u p)

/-- The terminal reward is computed from the stored vertex and read-only input. -/
theorem acceptBool_inSpace :
    ComputableInSpace (fun (u, a) => F.acceptBool a u) (encPair encNat enc) encBool
      fun (u, a) => (encNat u).length + Nat.log2 (enc a).length := by
  have h := F.computableInLogSpace_acceptBool.comp ((ComputableInLogSpace.snd encNat enc).pair
    (ComputableInLogSpace.fst encNat enc))
  refine h.inSpace_context (.of_le_linear 0 1 fun p => ?_)
  cases F.acceptBool p.2 p.1 <;> simp

private theorem map_val_cast {P : ℕ} (a : α) (hP : F.dim a ≤ P)
    {o : Option (ℕ × ℕ)} (h : ∀ v q, o = some (v, q) → v < F.dim a) :
    (o.map (fun (v, q) => ((v : ZMod P), q))).map (fun (v, q) => (v.val, q)) = o := by
  cases o with
  | none => rfl
  | some vq =>
    obtain ⟨v, q⟩ := vq
    simp only [Option.map_some, ZMod.val_natCast_of_lt ((h v q rfl).trans_le hP)]

/-- A field-valued outgoing port can be read using its natural-number representatives. -/
theorem baseOut_map_val {P : ℕ} {a : α} (hP : F.dim a ≤ P) (u : ZMod P) (p : ℕ) :
    (F.baseOut a P u p).map (fun (v, q) => (v.val, q)) = F.outPortNat a u.val p :=
  F.map_val_cast a hP fun _ _ he => (F.bounds_of_outPortNat_eq_some a he).2.2.1

/-- A field-valued incoming port can be read using its natural-number representatives. -/
theorem baseIn_map_val {P : ℕ} {a : α} (hP : F.dim a ≤ P) (v : ZMod P) (q : ℕ) :
    (F.baseIn a P v q).map (fun (u, p) => (u.val, p)) = F.inPortNat a v.val q :=
  F.map_val_cast a hP fun u p he =>
    (F.bounds_of_outPortNat_eq_some a ((F.outPortNat_eq_some_iff a u p v.val q).mpr he)).1

end Cslib.Complexity.PairedTimeLayerFamily
