/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ProcSystem

/-!
# The values of a system of procedures

A system of procedures whose calls descend in a rank has a value at every parameter: the run of the
script of the procedure, with the values of the parameters of its requests. So a system defines its
own semantics, and its correctness is a separate statement by induction on the rank.

The parameters of a request are those of the waiting frame below it and of the request: they
contain what the request means.

## Main definitions

* `Turing.MultiTapeTM.ProcSystem.Meaning`: the semantics of a system: the meaning of a request from
  that of its caller, the procedures and leaves of a meaning, and the rank.
* `Turing.MultiTapeTM.ProcSystem.Meaning.value`: the value at a meaning.

## Main results

* `Turing.MultiTapeTM.ProcSystem.Meaning.value_proc`,
  `Turing.MultiTapeTM.ProcSystem.Meaning.value_leaf`: the value is that of the script or the leaf.
* `Turing.MultiTapeTM.ProcSystem.Meaning.calls`: the recursion returns the value.
-/

public section

namespace Turing.MultiTapeTM

namespace Script

variable {Q β R σ : Type}

/-- All requests of a script have a property. -/
@[expose] def AllAsk (A : Q → Prop) : Script Q β R → Prop
  | ret _ => True
  | ask q next => A q ∧ ∀ b, AllAsk A (next b)

/-- The requests of a script that a body follows are those of saved frames. -/
theorem Follows.allAsk {Z : Type} {view : Z × Option β → (Z × Q) ⊕ R} {Ok : Z → Q → Prop}
    {p : Script Q β R} {c : Z × Option β} (h : Follows view Ok p c) :
    p.AllAsk fun q => ∃ z, Ok z q := by
  induction p generalizing c with
  | pure r => trivial
  | liftBind q next ih =>
    obtain ⟨z, -, hok, hn⟩ := h
    exact ⟨⟨z, hok⟩, fun b => ih b (hn b)⟩

/-- The run of a script depends on the answers to its requests only, at the states that occur. -/
theorem run_congr {A : Q → Prop} {Inv : σ → Prop} {oracle oracle' : Q → σ → β × σ}
    {p : Script Q β R} (hp : p.AllAsk A)
    (h : ∀ q s, A q → Inv s → oracle q s = oracle' q s ∧ Inv (oracle q s).2) {s : σ} (hs : Inv s) :
    p.run oracle s = p.run oracle' s ∧ Inv (p.run oracle s).2 := by
  induction p generalizing s with
  | pure r => exact ⟨rfl, hs⟩
  | liftBind q next ih =>
    obtain ⟨hq, hn⟩ := hp
    obtain ⟨h₁, h₂⟩ := h q s hq hs
    have h₃ := ih _ (hn (oracle q s).1) h₂
    refine ⟨?_, h₃.2⟩
    refine h₃.1.trans ?_
    change run oracle' (next (oracle q s).1) (oracle q s).2 =
      run oracle' (next (oracle' q s).1) (oracle' q s).2
    rw [h₁]

end Script

namespace ProcSystem

variable {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}

/-- **The semantics of a system** on an input `a`: the meaning of a request is a parameter that is
computed from the meaning of the caller. The legal meanings descend in a rank along the calls, and
pay for the frames that wait. -/
structure Meaning (P : ProcSystem encA encPar encReq encB encS) (a : α) where
  /-- The meaning of a request of a caller. -/
  step : Par → Req → Par
  /-- The kind of a meaning. -/
  kind : Par → Option P.κ
  /-- The answer of a leaf. -/
  leaf : Par → σ → β × σ
  /-- The legal meanings. -/
  Legal : Par → Prop
  /-- The rank. -/
  rank : Par → ℕ
  /-- The space of a meaning. -/
  need : Par → ℕ
  /-- The legal states. -/
  Inv : σ → Prop
  /-- A bound of the frames and states. -/
  W : ℕ
  par_cons : ∀ (q : Req) (f : P.Frame) (l : List P.Frame),
    P.par ((q, f :: l), a) = step (P.par ((f.1, l), a)) q
  kind_eq : ∀ (q : Req) (l : List P.Frame), Legal (P.par ((q, l), a)) →
    P.kind q = kind (P.par ((q, l), a))
  leaf_eq : ∀ (q : Req) (l : List P.Frame) s, Legal (P.par ((q, l), a)) → P.kind q = none →
    Inv s → P.leaf (((q, l), s), a) = leaf (P.par ((q, l), a)) s
  leaf_inv : ∀ p s, Legal p → kind p = none → Inv s → Inv (leaf p s).2
  state_le : ∀ s, Inv s → (encS s).length ≤ W
  entry_le : ∀ (q : Req) (l : List P.Frame), Legal (P.par ((q, l), a)) →
    (P.encFrame (q, none)).length ≤ W
  call : ∀ (q : Req) (l : List P.Frame) k z q', Legal (P.par ((q, l), a)) →
    P.kind q = some k → (P.proc k).Saves (P.par ((q, l), a)) z q' →
      Legal (step (P.par ((q, l), a)) q') ∧
      rank (step (P.par ((q, l), a)) q') < rank (P.par ((q, l), a)) ∧
      (P.encFrame (q, some ⟨k, z⟩)).length ≤ W ∧
      (P.encFrame (q, some ⟨k, z⟩)).length + 1 + need (step (P.par ((q, l), a)) q') ≤
        need (P.par ((q, l), a))

namespace Meaning

variable {P : ProcSystem encA encPar encReq encB encS} {a : α} (X : P.Meaning a) [Inhabited β]

/-- The value at a meaning, with a bound of the depth of the calls. -/
noncomputable def valueBelow : ℕ → Par → σ → β × σ
  | 0, _, s => (default, s)
  | n + 1, p, s => (X.kind p).elim (X.leaf p s) fun k =>
      ((P.proc k).script p).run (fun q => valueBelow n (X.step p q)) s

/-- **The value at a meaning.** -/
noncomputable def value (p : Par) : σ → β × σ := X.valueBelow (X.rank p + 1) p

/-- The meanings of requests above waiting frames. -/
def Occurs (p : Par) : Prop := X.Legal p ∧ ∃ q l, p = P.par ((q, l), a)

variable {X}

omit [Inhabited β] in
theorem Occurs.call {p : Par} (hp : X.Occurs p) {k : P.κ} (hk : X.kind p = some k)
    {z : (P.proc k).Z} {q' : Req} (h : (P.proc k).Saves p z q') :
    X.Occurs (X.step p q') ∧ X.rank (X.step p q') < X.rank p := by
  obtain ⟨hp, q, l, rfl⟩ := hp
  have hk' := (X.kind_eq q l hp).trans hk
  obtain ⟨h₁, h₂, -⟩ := X.call q l k z q' hp hk' h
  exact ⟨⟨h₁, q', (q, some ⟨k, z⟩) :: l, (X.par_cons q' (q, some ⟨k, z⟩) l).symm⟩, h₂⟩

/-- A bound above the rank does not matter, and the values keep the legal states. -/
theorem valueBelow_eq {p : Par} (hp : X.Occurs p) {n : ℕ} (hn : X.rank p < n) {s : σ}
    (hs : X.Inv s) : X.valueBelow n p s = X.value p s ∧ X.Inv (X.valueBelow n p s).2 := by
  have key : ∀ m n, ∀ p, X.Occurs p → X.rank p < n → X.rank p < m → ∀ s, X.Inv s →
      X.valueBelow n p s = X.valueBelow m p s ∧ X.Inv (X.valueBelow n p s).2 := by
    intro m
    induction m with
    | zero => intro n p _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro n p hp hn hm s hs
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [valueBelow, valueBelow]
      rcases hk : X.kind p with _ | k
      · exact ⟨rfl, X.leaf_inv p s hp.1 hk hs⟩
      · simp only [Option.elim_some]
        refine Script.run_congr ((P.proc k).follows p).allAsk (fun q s hq hs => ?_) hs
        obtain ⟨z, hz⟩ := hq
        obtain ⟨h₁, h₂⟩ := hp.call hk hz
        exact ih n _ h₁ (by omega) (by omega) s hs
  exact key _ _ p hp hn (Nat.lt_succ_self _) s hs

theorem value_leaf {p : Par} (hk : X.kind p = none) (s : σ) : X.value p s = X.leaf p s := by
  rw [value, valueBelow, hk]
  rfl

/-- **The value at a procedure** is the run of its script with the values of its requests. -/
theorem value_proc {p : Par} (hp : X.Occurs p) {k : P.κ} (hk : X.kind p = some k) {s : σ}
    (hs : X.Inv s) :
    X.value p s = ((P.proc k).script p).run (fun q => X.value (X.step p q)) s := by
  rw [value, valueBelow, hk]
  refine (Script.run_congr (Inv := X.Inv) ((P.proc k).follows p).allAsk
    (fun q s hq hs => ?_) hs).1
  obtain ⟨z, hz⟩ := hq
  obtain ⟨h₁, h₂⟩ := hp.call hk hz
  exact valueBelow_eq h₁ h₂ hs

theorem value_inv {p : Par} (hp : X.Occurs p) {s : σ} (hs : X.Inv s) :
    X.Inv (X.value p s).2 := (valueBelow_eq hp (Nat.lt_succ_self _) hs).2

/-- **The recursion returns the value.** -/
theorem calls (q : Req) (l : List P.Frame) (h : X.Legal (P.par ((q, l), a))) {s : σ}
    (hs : X.Inv s) : Calls P.body P.encFrame encS a X.W l (((q, none), none), s)
      (X.need (P.par ((q, l), a))) (X.value (P.par ((q, l), a)) s) := by
  induction hr : X.rank (P.par ((q, l), a)) using Nat.strong_induction_on generalizing q l s with
  | _ r ih =>
    have hp : X.Occurs (P.par ((q, l), a)) := ⟨h, q, l, rfl⟩
    rcases hk : P.kind q with _ | k
    · rw [value_leaf ((X.kind_eq q l h).symm.trans hk), ← X.leaf_eq q l s h hk hs]
      exact P.calls_leaf hk (X.entry_le q l h) (X.state_le s hs)
    · rw [value_proc hp ((X.kind_eq q l h).symm.trans hk) hs]
      refine P.calls_proc hk rfl (Inv := X.Inv) (X.entry_le q l h)
        (fun z q' hz => (X.call q l k z q' h hk hz).2.2.1) X.state_le
        (fun z q' s hz hs => ?_) hs
      obtain ⟨h₁, h₂, -, h₃⟩ := X.call q l k z q' h hk hz
      have hcons := X.par_cons q' (q, some ⟨k, z⟩) l
      have hp' := (hp.call ((X.kind_eq q l h).symm.trans hk) hz).1
      refine ⟨value_inv hp' hs, X.need (X.step (P.par ((q, l), a)) q'), h₃, ?_⟩
      have := ih _ (hr ▸ h₂) q' ((q, some ⟨k, z⟩) :: l) (by rw [hcons]; exact h₁) hs
        (by rw [hcons])
      rwa [hcons] at this

end Meaning

end ProcSystem

end Turing.MultiTapeTM
