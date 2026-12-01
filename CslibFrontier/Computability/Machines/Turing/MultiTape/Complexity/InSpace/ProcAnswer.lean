/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures with other answers

A procedure whose requests are answered with values of a larger type, as part of a system of
procedures with several types of answers.

## Main definitions

* `Turing.MultiTapeTM.Proc.mapAns`: change of the answers.

## Main results

* `Turing.MultiTapeTM.Proc.run_mapAns`: the runs.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

namespace Script

variable {Q β β' R : Type}

/-- The script with other answers. -/
@[expose] def mapAns (g : β' → β) : Script Q β R → Script Q β' R
  | ret r => ret r
  | ask q next => ask q fun b => mapAns g (next (g b))

theorem All.mapAns {g : β' → β} {P : R → Prop} {p : Script Q β R} (h : p.All P) :
    (p.mapAns g).All P := by
  induction p with
  | pure r => exact h
  | liftBind q next ih => exact fun b => ih (g b) (h (g b))

/-- Following a script with other answers. -/
theorem Follows.mapAns {Z : Type} {view : Z × Option β → (Z × Q) ⊕ R} {Ok : Z → Q → Prop}
    {g : β' → β} {p : Script Q β R} {z : Z} {o : Option β'} (h : Follows view Ok p (z, o.map g)) :
    Follows (fun c => view (c.1, c.2.map g)) Ok (p.mapAns g) (z, o) := by
  induction p generalizing z o with
  | pure r => exact h
  | liftBind q next ih =>
    obtain ⟨z', hz, hok, hnext⟩ := h
    exact ⟨z', hz, hok, fun b => ih (g b) (o := some b) (hnext (g b))⟩

end Script

namespace Proc

variable {Par Q β β' R σ : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encB' : β' ↪ List Bool} {encR : R ↪ List Bool}

/-- A function of the answers. -/
@[expose] def mapAns (p : Proc encP encQ encB encR) (g : β' → β)
    (hg : ComputableInSpace g encB' encB fun b => (encB' b).length) :
    Proc encP encQ encB' encR where
  Z := p.Z
  enc := p.enc
  start := p.start
  view x := p.view (x.1, x.2.1, x.2.2.map g)
  script x := (p.script x).mapAns g
  Saves := p.Saves
  Res := p.Res
  start_space := p.start_space
  view_space := by
    have ho := optionElim (encA := encB') (encE := encOption encB) none (budget_optionSome hg)
    have ho' : ComputableInSpace (fun o : Option β' => o.map g) (encOption encB') (encOption encB)
        fun o => (encOption encB' o).length := ho.of_enc_eq fun o => by cases o <;> rfl
    have hc := snd encP (encPair p.enc (encOption encB'))
    exact budget_comp_linear p.view_space (budget_prod (fst encP (encPair p.enc (encOption encB')))
      (budget_prod hc.fst' (budget_comp_linear ho' hc.snd')))
  follows x := Script.Follows.mapAns (o := none) (p.follows x)
  all x := (p.all x).mapAns

/-- **The run with other answers.** -/
theorem run_mapAns (p : Proc encP encQ encB encR) {g : β' → β}
    (hg : ComputableInSpace g encB' encB fun b => (encB' b).length) {oracle : Q → σ → β × σ}
    {oracle' : Q → σ → β' × σ}
    (h : ∀ q s, (g (oracle' q s).1, (oracle' q s).2) = oracle q s) (x : Par) (s : σ) :
    ((p.mapAns g hg).script x).run oracle' s = (p.script x).run oracle s := by
  change ((p.script x).mapAns g).run oracle' s = _
  induction p.script x generalizing s with
  | pure r => rfl
  | liftBind q next ih =>
    refine (ih (g (oracle' q s).1) (oracle' q s).2).trans ?_
    change _ = Script.run oracle (next (oracle q s).1) (oracle q s).2
    rw [← h]

end Proc

end Turing.MultiTapeTM
