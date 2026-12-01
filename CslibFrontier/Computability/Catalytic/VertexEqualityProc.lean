/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.VertexEquality
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# The equality test of two endpoints as a procedure

The equality test of two vertices visits them in 64 phases. A phase acts on a catalytic memory and
a bit, at one of the two vertices. Here the test is a procedure whose requests are the visits. Its
frame holds the phase and the bit, and after the last phase the memory is as before.

## Main definitions

* `Cslib.Catalytic.eqProc`: the procedure.

## Main results

* `Cslib.Catalytic.run_eqProc`: it decides the equality of the vertices and restores the memory.
* `Cslib.Catalytic.length_eqProc_le`: its frames have constant length.
-/

public section

namespace Cslib.Catalytic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The requests of the test: a phase and the bit. -/
abbrev EqReq : Type := Fin 64 × ZMod 2

variable {Par Ans : Type} {encP : Par ↪ List Bool} {encQ : Option EqReq ↪ List Bool}
  {encB : Ans ↪ List Bool}
  (hQ : ComputableInSpace (fun q : EqReq => some q) (encFinite EqReq) encQ
    fun q => (encFinite EqReq q).length)
  (bit : Ans → ZMod 2) (hbit : ComputableInSpace bit encB (encFinite (ZMod 2))
    fun b => (encB b).length)

/-- A phase of the test. -/
noncomputable def eqRound : Proc (encRound encP (encFinite (ZMod 2)) (encFinite (Fin 64))) encQ encB
    (encFinite (ZMod 2)) :=
  Proc.ask (fun (_, l, p) => some (p, l)) (fun (_, b) => bit b)
    (by
      have hx := snd encP (encPair (encFinite (ZMod 2)) (encFinite (Fin 64)))
      exact budget_comp_linear hQ (budget_finite (encC := encFinite EqReq)
        (fun q : ZMod 2 × Fin 64 => (q.2, q.1)) hx))
    (budget_comp_linear hbit (snd _ _))

/-- The next phase. -/
@[expose] def nextPhase (p : Fin 64) : Option (Fin 64) :=
  if h : p.val + 1 < 64 then some ⟨p.val + 1, h⟩ else none

/-- The phases from `p` on. -/
theorem finRange_split {L : List (Fin 64)} {p : Fin 64} {L' : List (Fin 64)}
    (h : List.finRange 64 = L ++ p :: L') : nextPhase p = L'.head? := by
  have hp : (List.finRange 64)[L.length]? = some p := by simp [h]
  have hp' : (List.finRange 64)[L.length + 1]? = L'.head? := by
    rw [h, List.getElem?_append_right (by omega)]
    simp [List.head?_eq_getElem?]
  have hlt : L.length < 64 := by
    have := (List.getElem?_eq_some_iff.1 hp).1
    simpa using this
  rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_finRange] at hp
  have hv : p.val = L.length := by
    have := Option.some.inj hp
    rw [← this]; rfl
  rw [← hp']
  unfold nextPhase
  by_cases hn : L.length + 1 < 64
  · rw [List.getElem?_eq_getElem (by simpa using hn), List.getElem_finRange,
      dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (by simp [hv])
  · rw [List.getElem?_eq_none (by simp; omega), dite_eq_right (by omega)]

/-- The phases of the test, with the bit. -/
noncomputable def eqLoop : Proc encP encQ encB (encFinite (ZMod 2)) :=
  (eqRound hQ bit hbit).loop none (fun x => nextPhase x.2) (fun _ => 0) (fun _ => some 0)
    (fun _ => List.finRange 64) (budget_const _) (budget_const _)
    (budget_finite (encC := encOption (encFinite (Fin 64))) nextPhase (snd _ _))
    (fun _ => by simp [List.finRange_succ]) (fun _ _ _ _ h => finRange_split h)
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)

/-- **The equality test.** -/
noncomputable def eqProc : Proc encP encQ encB encBool :=
  (eqLoop hQ bit hbit).map (fun x => decide (x.2 = 1))
    (budget_finite (encC := encBool) (fun l : ZMod 2 => decide (l = 1)) (snd _ _))

section Run

variable {κ Memory : Type} {B n : ℕ} {represent : VertexCatState B n → Memory}
  {oracle : Option EqReq → κ × Memory → Ans × κ × Memory} {x y : ℕ} {k : κ}

private theorem run_loop_state {ι R σ : Type} {oracle : Option EqReq → σ → Ans × σ}
    (hn : ∀ s, (oracle none s).2 = s) {p : R → ι → Script (Option EqReq) Ans R}
    {G : R × σ → ι → R × σ} (hp : ∀ r i s, (p r i).run oracle s = G (r, s) i) (L : List ι) (r : R)
    (s : σ) : (Proc.loopScript none p r L).run oracle s = L.foldl G (r, s) := by
  induction L generalizing r s with
  | nil => rfl
  | cons i L ih =>
    rcases L with _ | ⟨j, L⟩
    · exact hp r i s
    · rw [Proc.loopScript, Proc.run_seqScript _ _ (hp r i s) (hn _), ih]
      rfl

/-- **The equality test** decides the equality of the vertices, if a request acts at the vertex of
its phase, and restores the represented memory. -/
theorem run_eqProc (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (hv : ∀ (p : Fin 64) (l : ZMod 2) (cat : VertexCatState B n),
      let r := (vertexEqProc B n).step p (bif (vertexEqProc B n).side p then y else x) (cat, l)
      bit (oracle (some (p, l)) (k, represent cat)).1 = r.2 ∧
        (oracle (some (p, l)) (k, represent cat)).2 = (k, represent r.1))
    (hn : ∀ s, (oracle none s).2 = s) (z : Par) (cat : VertexCatState B n) :
    ((eqProc (encP := encP) hQ bit hbit).script z).run oracle (k, represent cat) =
      (decide (x = y), (k, represent cat)) := by
  set P := vertexEqProc B n with hP
  let G : ZMod 2 × κ × Memory → Fin 64 → ZMod 2 × κ × Memory :=
    fun t p => (bit (oracle (some (p, t.1)) t.2).1, (oracle (some (p, t.1)) t.2).2)
  have hloop : ((eqLoop (encP := encP) hQ bit hbit).script z).run oracle (k, represent cat) =
      (List.finRange 64).foldl G (0, k, represent cat) := by
    refine run_loop_state hn (G := G) (fun r p s => ?_) _ _ _
    simp only [eqRound, Proc.ask, Script.run_ask, Script.run_ret, G]
  have hfold (L : List (Fin 64)) (l : ZMod 2) (cat : VertexCatState B n) :
      L.foldl G (l, k, represent cat) =
        let r := L.foldl (fun s p => P.step p (bif P.side p then y else x) s) (cat, l)
        (r.2, k, represent r.1) := by
    induction L generalizing l cat with
    | nil => rfl
    | cons p L ih =>
      obtain ⟨h₁, h₂⟩ := hv p l cat
      rw [List.foldl_cons, List.foldl_cons]
      have hG : G (l, k, represent cat) p = ((P.step p (bif P.side p then y else x) (cat, l)).2, k,
          represent (P.step p (bif P.side p then y else x) (cat, l)).1) := Prod.ext h₁ h₂
      rw [hG, ih]
  rw [eqProc, Proc.script_map, Script.run_bind, Script.run_ret, hloop, hfold]
  have hrun := run_vertexEqProc hx hy cat 0
  rw [ExcursionProc.run, Fin.foldl_eq_finRange_foldl] at hrun
  dsimp only
  rw [hrun]
  refine Prod.ext ?_ rfl
  by_cases h : x = y <;> simp [h]

end Run

/-- The frames of the test have constant length, and its requests are phases. -/
theorem length_eqProc_le {x : Par} {z : (eqProc (encP := encP) hQ bit hbit).Z} {q : Option EqReq}
    (_h : (eqProc (encP := encP) hQ bit hbit).Saves x z q) :
    ((eqProc (encP := encP) hQ bit hbit).enc z).length ≤ 300 := by
  have h : (eqLoop (encP := encP) hQ bit hbit).Saves x z q := _h
  have he : (eqProc (encP := encP) hQ bit hbit).enc z =
    (eqLoop (encP := encP) hQ bit hbit).enc z := rfl
  rw [he]
  obtain ⟨l, p, -, -, h⟩ := Proc.saves_loop (items := fun _ => List.finRange 64)
    (Inv := fun _ _ _ => True) (noop := none) (p := eqRound (encP := encP) hQ bit hbit) h
  have hl := length_encFinite_lt l
  have hp := length_encFinite_lt p
  rw [Nat.card_eq_fintype_card, ZMod.card] at hl
  rw [Nat.card_fin] at hp
  rcases h with ⟨-, h⟩ | ⟨z', -, h⟩
  · exact h.le.trans (by omega)
  · have hz : ((eqRound (encP := encP) hQ bit hbit).enc z').length = 0 := rfl
    exact h.le.trans (by omega)

end Cslib.Catalytic
