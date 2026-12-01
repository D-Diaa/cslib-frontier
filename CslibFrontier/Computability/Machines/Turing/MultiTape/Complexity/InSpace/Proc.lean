/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Script
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures

A procedure of a recursion with calls: its frames, the answer on a frame and a returned value, in
linear space, and the script that it follows. Procedures are composed in sequence and by loops.
At the boundary of two parts they make an empty request, so that the answer of a composed procedure
is that of one of its parts.

## Main definitions

* `Turing.MultiTapeTM.Proc`: procedures.
* `Turing.MultiTapeTM.Proc.ask`, `Turing.MultiTapeTM.Proc.bind`, `Turing.MultiTapeTM.Proc.loop`: a
  request, sequence and loops.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

/-- A procedure with parameters `Par`, requests `Q`, answers `β` and results `R`. -/
structure Proc {Par Q β R : Type} (encP : Par ↪ List Bool) (encQ : Q ↪ List Bool)
    (encB : β ↪ List Bool) (encR : R ↪ List Bool) where
  /-- The frames. -/
  Z : Type
  /-- The encoding of the frames. -/
  enc : Z ↪ List Bool
  /-- The first frame. -/
  start : Par → Z
  /-- The answer on a frame and a returned value. -/
  view : Par × (Z × Option β) → (Z × Q) ⊕ R
  /-- The script. -/
  script : Par → Script Q β R
  /-- The frames that are saved at a request. -/
  Saves : Par → Z → Q → Prop
  start_space : ComputableInSpace start encP enc fun p => (encP p).length
  view_space : ComputableInSpace view (encPair encP (encPair enc (encOption encB)))
    (encSum (encPair enc encQ) encR) fun p => (encPair encP (encPair enc (encOption encB)) p).length
  follows : ∀ p, Script.Follows (fun c => view (p, c)) (Saves p) (script p) (start p, none)

namespace Proc

variable {Par Q β R R' ι : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool} {encR' : R' ↪ List Bool} {encI : ι ↪ List Bool}

/-- A request, and a function of the answer. -/
@[expose] def ask (q : Par → Q) (f : Par × β → R)
    (hq : ComputableInSpace q encP encQ fun p => (encP p).length)
    (hf : ComputableInSpace f (encPair encP encB) encR fun p => (encPair encP encB p).length) :
    Proc encP encQ encB encR where
  Z := Unit
  enc := encUnit
  start _ := ()
  view p := p.2.2.elim (.inl ((), q p.1)) fun b => .inr (f (p.1, b))
  script p := .ask (q p) fun b => .ret (f (p, b))
  Saves p _ q' := q' = q p
  start_space := budget_const ()
  view_space := by
    have h := optionElimSnd (encE := encSum (encPair encUnit encQ) encR)
      (f := fun p => Sum.inl ((), q p)) (g := fun p : Par × β => Sum.inr (f p))
      (budget_sumInl (budget_prod (budget_const ()) hq)) (budget_sumInr hf)
    exact budget_comp_linear h (budget_prod (fst encP (encPair encUnit (encOption encB)))
      (snd encP (encPair encUnit (encOption encB))).snd')
  follows p := ⟨(), rfl, rfl, fun _ => rfl⟩

/-- The answer of a procedure that may not have started. -/
@[expose] def again (k : Proc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    (k.Z × Q) ⊕ R :=
  z.elim (k.view (x, (k.start x, none))) fun z => k.view (x, (z, o))

theorem again_eq (k : Proc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    again k x z o = k.view (x, z.elim (k.start x, none) fun z => (z, o)) := by
  cases z <;> rfl

theorem again_space (k : Proc encP encQ encB encR) :
    ComputableInSpace (fun p : (Par × Option β) × Option k.Z => again k p.1.1 p.2 p.1.2)
      (encPair (encPair encP (encOption encB)) (encOption k.enc)) (encSum (encPair k.enc encQ) encR)
      fun p => (encPair (encPair encP (encOption encB)) (encOption k.enc) p).length := by
  have hx := fst encP (encOption encB)
  have h₁ := budget_comp_linear k.view_space (budget_prod hx
    (budget_prod (budget_comp_linear k.start_space hx) (budget_const none)))
  have hp := fst (encPair encP (encOption encB)) k.enc
  have h₂ := budget_comp_linear k.view_space (budget_prod hp.fst'
    (budget_prod (snd (encPair encP (encOption encB)) k.enc) hp.snd'))
  exact optionElimSnd h₁ h₂

/-- The script of two procedures in sequence. -/
@[expose] def seqScript (noop : Q) (p : Script Q β R) (k : R → Script Q β R') : Script Q β R' :=
  p.bind fun r => .ask noop fun _ => k r

section Seq

variable (p : Proc encP encQ encB encR) (k : Proc (encPair encP encR) encQ encB encR') (noop : Q)

/-- The answer of a sequence in its first part. -/
@[expose] def seqFst : ((p.Z × Q) ⊕ R) → ((p.Z ⊕ R × Option k.Z) × Q) ⊕ R' :=
  Sum.elim (fun q => .inl (.inl q.1, q.2)) fun r => .inl (.inr (r, none), noop)

/-- The answer of a sequence in its second part. -/
@[expose] def seqSnd (p : Proc encP encQ encB encR) (k : Proc (encPair encP encR) encQ encB encR')
    (q : R × ((k.Z × Q) ⊕ R')) : ((p.Z ⊕ R × Option k.Z) × Q) ⊕ R' :=
  q.2.elim (fun q' => .inl (.inr (q.1, some q'.1), q'.2)) .inr

/-- Two procedures in sequence. -/
@[expose] def seq : Proc encP encQ encB encR' where
  Z := p.Z ⊕ R × Option k.Z
  enc := encSum p.enc (encPair encR (encOption k.enc))
  start x := .inl (p.start x)
  view x := x.2.1.elim (fun z => seqFst p k noop (p.view (x.1, (z, x.2.2)))) fun y =>
    seqSnd p k (y.1, again k (x.1, y.1) y.2 x.2.2)
  script x := seqScript noop (p.script x) fun r => k.script (x, r)
  Saves x z q := z.elim (fun z => p.Saves x z q) fun y =>
    (y.2 = none ∧ q = noop) ∨ ∃ z, y.2 = some z ∧ k.Saves (x, y.1) z q
  start_space := budget_sumInl p.start_space
  view_space := by
    have h₁ : ComputableInSpace (seqFst p k noop) (encSum (encPair p.enc encQ) encR)
        (encSum (encPair (encSum p.enc (encPair encR (encOption k.enc))) encQ) encR')
        fun q => (encSum (encPair p.enc encQ) encR q).length :=
      sumElim (budget_sumInl (budget_prod (budget_sumInl (fst p.enc encQ)) (snd p.enc encQ)))
        (budget_sumInl (budget_prod (budget_sumInr (budget_prod (budget_id (.refl _))
          (budget_const none))) (budget_const noop)))
    have h₂ : ComputableInSpace (seqSnd p k) (encPair encR (encSum (encPair k.enc encQ) encR'))
        (encSum (encPair (encSum p.enc (encPair encR (encOption k.enc))) encQ) encR')
        fun q => (encPair encR (encSum (encPair k.enc encQ) encR') q).length := by
      have hr := fst encR (encPair k.enc encQ)
      have hq := snd encR (encPair k.enc encQ)
      exact sumElimSnd (budget_sumInl (budget_prod (budget_sumInr (budget_prod hr
        (budget_optionSome hq.fst'))) hq.snd')) (budget_sumInr (snd encR encR'))
    have hc := fst (encPair encP (encOption encB)) p.enc
    have hb₁ := budget_comp_linear h₁ (budget_comp_linear p.view_space (budget_prod hc.fst'
      (budget_prod (snd (encPair encP (encOption encB)) p.enc) hc.snd')))
    have hd := fst (encPair encP (encOption encB)) (encPair encR (encOption k.enc))
    have hy := snd (encPair encP (encOption encB)) (encPair encR (encOption k.enc))
    have hb₂ := budget_comp_linear h₂ (budget_prod hy.fst' (budget_comp_linear k.again_space
      (budget_prod (budget_prod (budget_prod hd.fst' hy.fst') hd.snd') hy.snd')))
    have hx := fst encP (encPair (encSum p.enc (encPair encR (encOption k.enc))) (encOption encB))
    have hz := snd encP (encPair (encSum p.enc (encPair encR (encOption k.enc))) (encOption encB))
    exact budget_comp_linear (sumElimSnd hb₁ hb₂) (budget_prod (budget_prod hx hz.snd') hz.fst')
  follows x := by
    have hk (r : R) (c : Option k.Z × Option β) (q : Script Q β R')
        (hq : Script.Follows (fun c => k.view ((x, r), c)) (k.Saves (x, r)) q
          (c.1.elim (k.start (x, r), none) fun z => (z, c.2))) :
        Script.Follows (fun c : (p.Z ⊕ R × Option k.Z) × Option β =>
          c.1.elim (fun z => seqFst p k noop (p.view (x, (z, c.2)))) fun y =>
            seqSnd p k (y.1, again k (x, y.1) y.2 c.2))
          (fun z q => z.elim (fun z => p.Saves x z q) fun y =>
            (y.2 = none ∧ q = noop) ∨ ∃ z, y.2 = some z ∧ k.Saves (x, y.1) z q)
          q (.inr (r, c.1), c.2) := by
      induction q generalizing c with
      | ret v =>
        have hq' : k.view _ = _ := hq
        simp only [Script.Follows, Sum.elim_inr, seqSnd, again_eq, hq']
      | ask q next ih =>
        obtain ⟨z, hz, hS, hnext⟩ := hq
        refine ⟨.inr (r, some z), ?_, .inr ⟨z, rfl, hS⟩, fun b => ih b (some z, some b) ?_⟩
        · simp only [Sum.elim_inr, seqSnd, again_eq, hz, Sum.elim_inl]
        · exact hnext b
    have hp (c : p.Z × Option β) (q : Script Q β R)
        (hq : Script.Follows (fun c => p.view (x, c)) (p.Saves x) q c) :
        Script.Follows (fun c : (p.Z ⊕ R × Option k.Z) × Option β =>
          c.1.elim (fun z => seqFst p k noop (p.view (x, (z, c.2)))) fun y =>
            seqSnd p k (y.1, again k (x, y.1) y.2 c.2))
          (fun z q => z.elim (fun z => p.Saves x z q) fun y =>
            (y.2 = none ∧ q = noop) ∨ ∃ z, y.2 = some z ∧ k.Saves (x, y.1) z q)
          (seqScript noop q fun r => k.script (x, r)) (.inl c.1, c.2) := by
      induction q generalizing c with
      | ret r =>
        have hq' : p.view _ = _ := hq
        refine ⟨.inr (r, none), ?_, .inl ⟨rfl, rfl⟩, fun b => hk r (none, some b) _ ?_⟩
        · simp only [Sum.elim_inl, seqFst, hq', Sum.elim_inr]
        · exact k.follows (x, r)
      | ask q next ih =>
        obtain ⟨z, hz, hS, hnext⟩ := hq
        refine ⟨.inl z, ?_, hS, fun b => ih b (z, some b) (hnext b)⟩
        simp only [Sum.elim_inl, seqFst, hz]
    exact hp (p.start x, none) _ (p.follows x)

end Seq

end Proc

end Turing.MultiTapeTM
