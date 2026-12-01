/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Systems of procedures

Finitely many procedures that call each other, as one recursion. A frame holds the request that it
answers and the frame of the procedure of this request.

## Main definitions

* `Turing.MultiTapeTM.encTagged`: the encoding of a value of one of finitely many types.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

section Tagged

variable {κ : Type} [Finite κ] {Z : κ → Type} (enc : ∀ k, Z k ↪ List Bool)

/-- The encoding of a value of one of finitely many types: the type, framed, and the value. -/
noncomputable def encTagged : (Σ k, Z k) ↪ List Bool where
  toFun x := encPair (encFinite κ) (encBits) (x.1, enc x.1 x.2)
  inj' := by
    rintro ⟨k, z⟩ ⟨k', z'⟩ h
    have h' := (encPair (encFinite κ) encBits).injective h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, h'⟩ := h'
    rw [(enc k).injective h']

theorem length_encTagged (k : κ) (z : Z k) :
    (encTagged enc ⟨k, z⟩).length = 2 * (encFinite κ k).length + 1 + (enc k z).length := by
  change (encPair (encFinite κ) encBits (k, enc k z)).length = _
  rw [length_encPair]
  rfl

variable {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}

/-- A value of one type, as a tagged value. -/
theorem budget_tag (k : κ) {f : α → Z k} (hf : ComputableInSpace f encA (enc k) S) :
    ComputableInSpace (fun a => (⟨k, f a⟩ : Σ k, Z k)) encA (encTagged enc) S :=
  (budget_prod (budget_const (encB := encFinite κ) k)
    (hf.of_enc_eq (encC := encBits) (g := fun a => enc k (f a)) fun _ => rfl)).of_enc_eq fun _ => rfl

/-- The tag of a tagged value. -/
theorem budget_tagOf {f : α → Σ k, Z k} (hf : ComputableInSpace f encA (encTagged enc) S) :
    ComputableInSpace (fun a => (f a).1) encA (encFinite κ) S :=
  (hf.of_enc_eq (encC := encPair (encFinite κ) encBits)
    (g := fun a => ((f a).1, enc (f a).1 (f a).2)) fun _ => rfl).fst'

open Classical in
/-- The value of a tagged value, if it has the type `k`. -/
noncomputable def untag (k : κ) (x : Σ k, Z k) : Option (Z k) :=
  if h : x.1 = k then some (h ▸ x.2) else none

omit [Finite κ] in
theorem untag_mk (k : κ) (z : Z k) : untag k ⟨k, z⟩ = some z := by simp [untag]

theorem budget_untag (k : κ) {f : α → Σ k, Z k}
    (hf : ComputableInSpace f encA (encTagged enc) S) :
    ComputableInSpace (fun a => untag k (f a)) encA (encOption (enc k)) S := by
  classical
  have hpair := hf.of_enc_eq (encC := encPair (encFinite κ) encBits)
    (g := fun a => ((f a).1, enc (f a).1 (f a).2)) fun _ => rfl
  have hsome := budget_optionSome hpair.snd'
  have hnone : ComputableInSpace (fun _ : α => (none : Option (List Bool))) encA
    (encOption encBits) S := budget_const none
  refine (budget_ite (budget_finite (encC := encBool) (fun k' => decide (k' = k))
    (budget_tagOf enc hf)) hsome hnone).of_enc_eq fun a => ?_
  rcases f a with ⟨k', z⟩
  by_cases h : k' = k
  · subst h
    simp [untag]
  · simp [untag, h]

end Tagged

/-- A system of procedures. The kind of a request is a procedure, or a *leaf*, which answers at once
and may change the state. The parameters of a request are computed from the waiting frames, the
public part of the state and the input. -/
structure ProcSystem {α Par Req β σ : Type} (encA : α ↪ List Bool) (encPar : Par ↪ List Bool)
    (encReq : Req ↪ List Bool) (encB : β ↪ List Bool) (encS : σ ↪ List Bool) where
  /-- The kinds of procedures. -/
  κ : Type
  finite : Finite κ
  /-- The kind of a request; a request without a kind is a leaf. -/
  kind : Req → Option κ
  /-- The procedures. -/
  proc : κ → Proc encPar encReq encB encB
  /-- The answers of the leaves. -/
  leaf : (Par × Req) × σ → β × σ
  /-- The parameters of a request above waiting frames. -/
  par : (((Req × List (Req × Option (Σ k, (proc k).Z))) × σ) × α) → Par
  kind_space : ComputableInSpace kind encReq (encOption (encFinite κ)) fun q => (encReq q).length
  leaf_space : ComputableInSpace leaf (encPair (encPair encPar encReq) encS) (encPair encB encS)
    fun x => (encPair (encPair encPar encReq) encS x).length
  par_space : ComputableInSpace par
    (encPair (encPair (encPair encReq (encList (encPair encReq (encOption
      (encTagged fun k => (proc k).enc))))) encS) encA) encPar fun x =>
        (encPair (encPair encReq (encList (encPair encReq (encOption
          (encTagged fun k => (proc k).enc))))) encS x.1).length + Nat.log2 (encA x.2).length

namespace ProcSystem

variable {α Par Req β σ : Type} {encA : α ↪ List Bool} {encPar : Par ↪ List Bool}
  {encReq : Req ↪ List Bool} {encB : β ↪ List Bool} {encS : σ ↪ List Bool}
  (P : ProcSystem encA encPar encReq encB encS)

/-- The frames: a request, and the frame of its procedure unless it has not started. -/
@[expose] def Frame : Type := Req × Option (Σ k, (P.proc k).Z)

/-- The encoding of the frames. -/
noncomputable def encFrame : P.Frame ↪ List Bool :=
  let _ := P.finite
  encPair encReq (encOption (encTagged fun k => (P.proc k).enc))

/-- The answer of a procedure, as that of the system. -/
@[expose] def wrap (q : Req) (k : P.κ) :
    (((P.proc k).Z × Req) ⊕ β) → (P.Frame × P.Frame) ⊕ β :=
  Sum.map (fun x => ((q, some ⟨k, x.1⟩), (x.2, none))) id

/-- The body of the recursion. -/
noncomputable def body (x : (((P.Frame × Option β) × List P.Frame) × σ) × α) :
    ((P.Frame × P.Frame) ⊕ β) × σ :=
  let p := P.par (((x.1.1.1.1.1, x.1.1.2), x.1.2), x.2)
  (P.kind x.1.1.1.1.1).elim
    ((.inr (P.leaf ((p, x.1.1.1.1.1), x.1.2)).1, (P.leaf ((p, x.1.1.1.1.1), x.1.2)).2))
    fun k => (P.wrap x.1.1.1.1.1 k ((P.proc k).again p (x.1.1.1.1.2.bind (untag k)) x.1.1.1.2), x.1.2)

variable {P} {W n : ℕ} {a : α} {l : List P.Frame}

/-- **A leaf** answers at once. -/
theorem calls_leaf {q : Req} (hq : P.kind q = none) {s : σ}
    (hf : (P.encFrame (q, none)).length ≤ W) (hs : (encS s).length ≤ W) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n
      (P.leaf ((P.par (((q, l), s), a), q), s)) := by
  refine .ret ?_ hf hs
  simp only [body, hq, Option.elim_none]

/-- **A request is answered by the run of the script of its procedure**, if the requests of the
script are answered by `oracle`. The parameters do not depend on the states that occur. -/
theorem calls_proc {q : Req} {k : P.κ} (hq : P.kind q = some k) {p : Par} {Inv : σ → Prop}
    {oracle : Req → σ → β × σ} (hp : ∀ s, Inv s → P.par (((q, l), s), a) = p)
    (hlen : ∀ z : Option (Σ k, (P.proc k).Z), (z = none ∨ ∃ z', z = some ⟨k, z'⟩) →
      (P.encFrame (q, z)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (hchild : ∀ z q' s, (P.proc k).Saves p z q' → Inv s → Inv (oracle q' s).2 ∧
      ∃ n₁, (P.encFrame (q, some ⟨k, z⟩)).length + 1 + n₁ ≤ n ∧
        Calls P.body P.encFrame encS a W ((q, some ⟨k, z⟩) :: l) (((q', none), none), s) n₁
          (oracle q' s))
    {s : σ} (hs : Inv s) :
    Calls P.body P.encFrame encS a W l (((q, none), none), s) n
      (((P.proc k).script p).run oracle s) := by
  have hrun := ((P.proc k).follows p).calls (body := P.body) (encF := P.encFrame) (encS := encS)
    (a := a) (W := W) (n := n) (l := l) (frame := fun z => (q, some ⟨k, z⟩))
    (child := fun q' => (q', none)) (oracle := oracle) (Inv := Inv)
    (fun c s hs => by
      simp only [body, hq, Option.elim_some, hp s hs, Proc.again_eq, Option.bind_some, untag_mk,
        wrap])
    (fun c s hs => ⟨hlen _ (.inr ⟨_, rfl⟩), hS s hs⟩)
    (fun z q' s hz hs => hchild z q' s hz hs) hs
  -- the first frame and that of the start of the procedure have the same answer
  have hb : P.body ((((((q, none) : P.Frame), (none : Option β)), l), s), a) =
      P.body ((((((q, some ⟨k, (P.proc k).start p⟩) : P.Frame), (none : Option β)), l), s), a) := by
    simp only [body, hq, Option.elim_some, hp s hs, Proc.again_eq, Option.bind_none,
      Option.bind_some, untag_mk, Option.elim_none]
  exact hrun.congr hb (hlen none (.inl rfl))

end ProcSystem

end Turing.MultiTapeTM
