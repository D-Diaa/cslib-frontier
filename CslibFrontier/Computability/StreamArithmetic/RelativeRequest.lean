/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Digit requests relative to a waiting caller

Saves an operand index and a signed binary offset. The stack reconstructs the
absolute place from the waiting procedure's place. If two places differ by a
bounded amount, only the offset affects the saved request length.

## Main definitions

* `Cslib.StreamArithmetic.IndexedDigitOffset`: the stored request.
* `Cslib.StreamArithmetic.relativeDigitRequests`: the procedure adapter.

## Main results

* `Cslib.StreamArithmetic.IndexedDigitOffset.length_ofRequest`: the encoded length bound.
* `Cslib.StreamArithmetic.run_relativeDigitRequests`: agreement with absolute requests.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Empty request, or the framed binary operand number followed by the binary digit place. -/
abbrev encIndexedDigitRequest : Option (ℕ × ℕ) ↪ List Bool := encOption (encPair encNat encNat)

/-- The operand and signed displacement from the caller's digit place. -/
structure IndexedDigitOffset where
  /-- Index of the requested operand. -/
  operand : ℕ
  /-- Whether the displacement increases the digit place. -/
  forward : Bool
  /-- Magnitude of the displacement. -/
  distance : ℕ

/-- Frame the binary operand index and direction bit before the binary distance. -/
enc_structure encIndexedDigitOffset : IndexedDigitOffset where
  operand : encNat, forward : encBool, distance : encNat

/-- Encode a request relative to the waiting caller's digit place. -/
@[expose] def IndexedDigitOffset.ofRequest (t : ℕ) (q : Option (ℕ × ℕ)) :
    Option IndexedDigitOffset :=
  q.map fun (i, j) =>
    if t ≤ j then ⟨i, true, j - t⟩ else ⟨i, false, t - j⟩

/-- Convert an absolute digit request to an offset in the common register budget. -/
theorem IndexedDigitOffset.budget_ofRequest {α : Type} {enc : α ↪ List Bool} {S t : α → ℕ}
    {q : α → Option (ℕ × ℕ)} (ht : ComputableInSpace t enc encNat S)
    (hq : ComputableInSpace q enc encIndexedDigitRequest S) :
    ComputableInSpace (fun x => IndexedDigitOffset.ofRequest (t x) (q x)) enc
      (encOption encIndexedDigitOffset) S := by
  let r := budget_optionGetD (0, 0) hq
  refine (budget_ite (budget_optionIsSome hq)
    (budget_optionSome (budget_ite (budget_natLe ht r.snd')
      (encIndexedDigitOffset_mk_budget r.fst' (budget_const true) (budget_natSub r.snd' ht))
      (encIndexedDigitOffset_mk_budget r.fst' (budget_const false) (budget_natSub ht r.snd'))))
    (budget_const none)).of_enc_eq ?_
  intro x
  cases q x with
  | none => simp [IndexedDigitOffset.ofRequest]
  | some ij =>
    obtain ⟨i, j⟩ := ij
    simp [IndexedDigitOffset.ofRequest, apply_ite]

/-- Reconstruct the operand and its absolute place from the waiting procedure's place. -/
@[expose] def IndexedDigitOffset.decodeRequest (t : ℕ) (q : Option IndexedDigitOffset) :
    Option (ℕ × ℕ) :=
  q.map fun r => (r.operand, if r.forward then t + r.distance else t - r.distance)

/-- Reconstruct an absolute request in the same budget as the caller's context. -/
theorem IndexedDigitOffset.budget_decodeRequest {α : Type} {enc : α ↪ List Bool} {S t : α → ℕ}
    {q : α → Option IndexedDigitOffset} (ht : ComputableInSpace t enc encNat S)
    (hq : ComputableInSpace q enc (encOption encIndexedDigitOffset) S) :
    ComputableInSpace (fun x => IndexedDigitOffset.decodeRequest (t x) (q x)) enc
      encIndexedDigitRequest S := by
  let r := budget_optionGetD (⟨0, false, 0⟩ : IndexedDigitOffset) hq
  let d := encIndexedDigitOffset_distance_budget r
  refine (budget_ite (budget_optionIsSome hq)
    (budget_optionSome (budget_prod (encIndexedDigitOffset_operand_budget r)
      (budget_ite (encIndexedDigitOffset_forward_budget r) (budget_natAdd ht d)
        (budget_natSub ht d))))
    (budget_const none)).of_enc_eq ?_
  intro x
  cases q x <;> simp [IndexedDigitOffset.decodeRequest]

/-- Reconstructing an encoded request recovers its operand and absolute place. -/
theorem IndexedDigitOffset.decodeRequest_ofRequest (t : ℕ) (q : Option (ℕ × ℕ)) :
    IndexedDigitOffset.decodeRequest t (IndexedDigitOffset.ofRequest t q) = q := by
  obtain _ | ⟨i, j⟩ := q
  · rfl
  by_cases h : t ≤ j
  · simp [IndexedDigitOffset.decodeRequest, IndexedDigitOffset.ofRequest, h, Nat.add_sub_of_le h]
  · have hj : j ≤ t := by omega
    simp [IndexedDigitOffset.decodeRequest, IndexedDigitOffset.ofRequest, h, Nat.sub_sub_self hj]

/-- A saved request depends in size on its operand index and the distance between places. -/
theorem IndexedDigitOffset.length_ofRequest (t i j B : ℕ) (h₁ : j ≤ t + B) (h₂ : t ≤ j + B) :
    (encOption encIndexedDigitOffset (IndexedDigitOffset.ofRequest t (some (i, j)))).length ≤
      2 * i.size + B.size + 5 := by
  have hi := Nat.size_eq_bits_len i
  have hB := Nat.size_eq_bits_len B
  by_cases h : t ≤ j
  · have hb : (j - t).bits.length ≤ B.bits.length := by
      simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (show j - t ≤ B by omega)
    simp [IndexedDigitOffset.ofRequest, h, encIndexedDigitOffset_apply]
    omega
  · have hb : (t - j).bits.length ≤ B.bits.length := by
      simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (show t - j ≤ B by omega)
    simp [IndexedDigitOffset.ofRequest, h, encIndexedDigitOffset_apply]
    omega

/-- Decoding can increase the binary place by at most the offset encoding length plus one. -/
theorem IndexedDigitOffset.size_decodeRequest_le {p : ℕ} {q : Option IndexedDigitOffset} {i j : ℕ}
    (h : IndexedDigitOffset.decodeRequest p q = some (i, j)) :
    j.size ≤ p.size + (encOption encIndexedDigitOffset q).length + 1 := by
  cases q with
  | none => simp [IndexedDigitOffset.decodeRequest] at h
  | some r =>
    have hl : r.distance.size ≤ (encOption encIndexedDigitOffset (some r)).length := by
      rw [encOption_some, List.length_cons, encIndexedDigitOffset_apply, length_encPair,
        length_encPair]
      dsimp only
      rw [length_encNat_eq_size r.distance]
      omega
    obtain ⟨_, rfl⟩ := Option.some.inj (show some (r.operand,
      if r.forward then p + r.distance else p - r.distance) = some (i, j) from h)
    split
    · have hsize := length_encNat_add_le_add p r.distance
      simp only [length_encNat_eq_size] at hsize
      omega
    · exact (Nat.size_le_size (Nat.sub_le _ _)).trans (by omega)

/-- The selected operand's binary index fits in the saved request. -/
theorem IndexedDigitOffset.size_operand_decodeRequest_le {p : ℕ} {q : Option IndexedDigitOffset}
    {i j : ℕ} (h : IndexedDigitOffset.decodeRequest p q = some (i, j)) :
    i.size ≤ (encOption encIndexedDigitOffset q).length := by
  cases q with
  | none => simp [IndexedDigitOffset.decodeRequest] at h
  | some r =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
    rw [encOption_some, List.length_cons, encIndexedDigitOffset_apply, length_encPair,
      length_encPair]
    simp only [length_encNat_eq_size]
    omega

section Proc

variable {Par B R : Type} {encP : Par ↪ List Bool} {encB : B ↪ List Bool} {encR : R ↪ List Bool}
  (p : Proc encP encIndexedDigitRequest encB encR)
  {place : Par → ℕ} (hp : ComputableInSpace place encP encNat fun x => (encP x).length)

/-- Keep each outgoing digit request relative to the caller's place. -/
@[expose] noncomputable def relativeDigitRequests :
    Proc encP (encOption encIndexedDigitOffset) encB encR :=
  p.mapAsk (fun (x, q) => IndexedDigitOffset.ofRequest (place x) q)
    (IndexedDigitOffset.budget_ofRequest (budget_comp_linear hp (fst encP encIndexedDigitRequest))
      (snd encP encIndexedDigitRequest))

/-- The adapted procedure runs the original script with every request encoded at its place. -/
theorem run_relativeDigitRequests_encoded {S : Type} (x : Par)
    (oracle : Option IndexedDigitOffset → S → B × S) (s : S) :
    ((relativeDigitRequests p hp).script x).run oracle s =
      (p.script x).run (fun q => oracle (IndexedDigitOffset.ofRequest (place x) q)) s :=
  Proc.run_mapAsk (IndexedDigitOffset.ofRequest (place x)) _ (fun _ _ => rfl) s

/-- The adapted procedure receives the original absolute requests after reconstruction. -/
theorem run_relativeDigitRequests {S : Type} (x : Par)
    (oracle : Option (ℕ × ℕ) → S → B × S) (s : S) :
    ((relativeDigitRequests p hp).script x).run
      (fun q => oracle (IndexedDigitOffset.decodeRequest (place x) q)) s =
      (p.script x).run oracle s :=
  Proc.run_mapAsk (IndexedDigitOffset.ofRequest (place x)) _
    (fun q _ => by rw [IndexedDigitOffset.decodeRequest_ofRequest]) s

end Proc

end Cslib.StreamArithmetic
