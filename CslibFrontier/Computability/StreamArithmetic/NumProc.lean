/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.NumExpr
public import CslibFrontier.Computability.StreamArithmetic.FrameBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The digits of normalized expressions

Each node of a normalized expression has a procedure for one of its digits. The parameters are the
place and the outer place, and a request `some (b, j)` is for the digit at the place `j` of the
child `b`, which is the digit `Cslib.StreamArithmetic.NumCtx.step`. So all procedures have the
same types, and can be parts of one system. The digits are the results of the runs. They form
streams with the values of the expressions, and saved frames are paid by the decrease of the clock.

## Main definitions

* `Cslib.StreamArithmetic.NumNode.proc`: the procedure of a node.
* `Cslib.StreamArithmetic.NumCtx.run`: run the node procedures with a stateful leaf reader.
* `Cslib.StreamArithmetic.NumCtx.dig`: the digits of the nodes, from those of the leaves.
* `Cslib.StreamArithmetic.NumCtx.answer`: the answers to the requests.

## Main results

* `Cslib.StreamArithmetic.NumCtx.run_proc`: the runs of the procedures.
* `Cslib.StreamArithmetic.NumCtx.run_eq_dig`: agreement with a state-preserving leaf reader.
* `Cslib.StreamArithmetic.NumExpr.streamVal_dig`: the value of the digits of an expression.
* `Cslib.StreamArithmetic.NumNode.length_saves_some_le`,
  `Cslib.StreamArithmetic.NumNode.length_saves_none_le`: the length of the saved frames.
* `Cslib.StreamArithmetic.NumExpr.exists_saves_bound`: the constants of an expression.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

/-! ### The procedures -/

/-- The parameters of a procedure: the place and the outer place, in unary. -/
abbrev encNumPar : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

/-- The digits. -/
noncomputable abbrev encDig : Dig ↪ List Bool := encFinite Dig

/-- The requests: the empty one, or a child and a place. -/
abbrev encNumReq : Option (Bool × ℕ) ↪ List Bool := encOption (encPair encBool encNat)

/-- The procedures of nodes. -/
abbrev NodeProc : Type 1 := Proc encNumPar encNumReq encDig encDig

/-- The digit of the rational number `p / q`. -/
@[expose] def constDig (p q t : ℕ) : Dig :=
  natDig (2 ^ t * p / q) (if t = 0 then 0 else 2 * (2 ^ (t - 1) * p / q))

/-- The negated digit. -/
@[expose] def negDig (d : Dig) : Dig := toDig (-d.val)

section Build

variable {Par A : Type} {encP : Par ↪ List Bool} {encA : A ↪ List Bool}

private theorem place_space : ComputableInSpace (fun x : ℕ × ℕ => x.1) encNumPar encNat
    fun x => (encNumPar x).length := budget_unaryToNat (fst encUnary encUnary)

private theorem slot_space {f : A → Bool × ℕ}
    (hf : ComputableInSpace f encA (encPair encBool encNat) fun a => (encA a).length) :
    ComputableInSpace (fun x : Par × Option A => x.2.map f) (encPair encP (encOption encA))
      encNumReq fun x => (encPair encP (encOption encA) x).length := by
  have h := optionElim (encA := encA) (encE := encNumReq) none (budget_optionSome hf)
  refine (budget_comp_linear h (snd encP (encOption encA))).of_enc_eq fun x => ?_
  obtain ⟨a, _ | j⟩ := x <;> rfl

/-- A procedure with other parameters and other names of the requests. -/
private noncomputable def slotProc (p : Proc encP (encOption encA) encDig encDig) (g : ℕ × ℕ → Par)
    (hg : ComputableInSpace g encNumPar encP fun x => (encNumPar x).length) (f : A → Bool × ℕ)
    (hf : ComputableInSpace f encA (encPair encBool encNat) fun a => (encA a).length) : NodeProc :=
  (p.mapAsk (fun x => x.2.map f) (slot_space hf)).comap g hg

private theorem run_slotProc {σ : Type} {oracle : Option (Bool × ℕ) → σ → Dig × σ}
    (p : Proc encP (encOption encA) encDig encDig) {g : ℕ × ℕ → Par}
    (hg : ComputableInSpace g encNumPar encP fun x => (encNumPar x).length) {f : A → Bool × ℕ}
    (hf : ComputableInSpace f encA (encPair encBool encNat) fun a => (encA a).length) (x : ℕ × ℕ)
    (s : σ) : ((slotProc p g hg f hf).script x).run oracle s =
      (p.script (g x)).run (fun q s => oracle (q.map f) s) s :=
  Proc.run_mapAsk (fun q : Option A => q.map f) _ (fun _ _ => rfl) s

private theorem saves_slotProc {p : Proc encP (encOption encA) encDig encDig} {g : ℕ × ℕ → Par}
    {hg : ComputableInSpace g encNumPar encP fun x => (encNumPar x).length} {f : A → Bool × ℕ}
    {hf : ComputableInSpace f encA (encPair encBool encNat) fun a => (encA a).length} {x : ℕ × ℕ}
    {z : (slotProc p g hg f hf).Z} {q' : Option (Bool × ℕ)}
    (h : (slotProc p g hg f hf).Saves x z q') : ∃ (z₀ : p.Z) (q : Option A), p.Saves (g x) z₀ q ∧
      q' = q.map f ∧ ((slotProc p g hg f hf).enc z).length = (p.enc z₀).length := by
  obtain ⟨q, hq, hq'⟩ := h
  exact ⟨z, q, hq, hq', rfl⟩

private theorem saves_slotProc_some {p : Proc encP (encOption encA) encDig encDig}
    {g : ℕ × ℕ → Par} {hg : ComputableInSpace g encNumPar encP fun x => (encNumPar x).length}
    {f : A → Bool × ℕ}
    {hf : ComputableInSpace f encA (encPair encBool encNat) fun a => (encA a).length} {x : ℕ × ℕ}
    {z : (slotProc p g hg f hf).Z} {q' : Bool × ℕ}
    (h : (slotProc p g hg f hf).Saves x z (some q')) : ∃ (z₀ : p.Z) (a : A),
      p.Saves (g x) z₀ (some a) ∧ q' = f a ∧
        ((slotProc p g hg f hf).enc z).length = (p.enc z₀).length := by
  obtain ⟨z₀, _ | a, hq, hq', hz⟩ := saves_slotProc h
  · simp at hq'
  · simp only [Option.map_some, Option.some.injEq] at hq'
    exact ⟨z₀, a, hq, hq', hz⟩

end Build

/-- The stream with value one at the indicated place and zero elsewhere. -/
@[expose] def unitBitDigit (place t : ℕ) : Dig :=
  if t = place then toDig 1 else zeroDig

/-- The single nonzero digit contributes its place value. -/
theorem streamVal_unitBitDigit (place : ℕ) :
    streamVal (fun t => (unitBitDigit place t).val) = (2 ^ place : ℝ)⁻¹ := by
  unfold streamVal
  rw [tsum_eq_single place]
  · simp [unitBitDigit, toDig]
  · intro t ht
    simp [unitBitDigit, ht, zeroDig]

/-- A single-bit stream digit requires only a comparison of the supplied indices. -/
theorem budget_unitBitDigit {α : Type} {enc : α ↪ List Bool} {S place t : α → ℕ}
    (hplace : ComputableInSpace place enc encNat S) (ht : ComputableInSpace t enc encNat S) :
    ComputableInSpace (fun x => unitBitDigit (place x) (t x)) enc encDig S := by
  refine (budget_ite (budget_natEq ht hplace) (budget_const (encB := encDig) (toDig 1))
    (budget_const zeroDig)).of_enc_eq fun x => ?_
  simp only [unitBitDigit, decide_eq_true_eq]

/-- A rational digit can be computed from binary numerator, denominator and place.
The workspace bound has to cover the value of the place since the calculation uses `2 ^ t`. -/
theorem budget_constDig {α : Type} {enc : α ↪ List Bool} {S p q t : α → ℕ}
    (hp : ComputableInSpace p enc encNat S) (hq : ComputableInSpace q enc encNat S)
    (ht : ComputableInSpace t enc encNat S) (htb : t ≼ S) :
    ComputableInSpace (fun x => constDig (p x) (q x) (t x)) enc encDig S := by
  have happ {u : α → ℕ} (hu : ComputableInSpace u enc encNat S) (hub : u ≼ S) :
      ComputableInSpace (fun x => 2 ^ u x * p x / q x) enc encNat S :=
    budget_natDiv (budget_natMul (budget_twoPow hu hub) hp) hq
  refine (budget_natDig (encB := encDig) (happ ht htb) (budget_ite (budget_natIsZero ht)
    (budget_const 0) (budget_natMul (budget_const 2) (happ (budget_natSub ht (budget_const 1))
      (BigOLe.trans (.of_le fun x => Nat.sub_le _ _) htb))))).of_enc_eq fun x => ?_
  simp only [constDig, decide_eq_true_eq]

/-- The procedure of a constant, which makes an empty request only. -/
private noncomputable def constProc (p q : ℕ) : NodeProc :=
  Proc.ask (fun _ => none) (fun x => constDig p q x.1.1) (budget_const none)
    (by
      have ht := (fst encNumPar encDig).fst'
      exact budget_constDig (budget_const p) (budget_const q) (budget_unaryToNat ht)
        (by simpa only [encUnary_apply, List.length_replicate] using ht.length_le))

/-- The procedure of a negation. -/
private noncomputable def negProc : NodeProc :=
  Proc.ask (fun x => some (false, x.1)) (fun x => negDig x.2)
    (budget_optionSome (budget_prod (budget_const false) place_space))
    (budget_finite negDig (snd encNumPar encDig))

private noncomputable abbrev encReq2 : Option (Fin 2 × ℕ) ↪ List Bool :=
  encOption (encPair (encFinite (Fin 2)) encNat)

private theorem req2_space : ComputableInSpace (fun q : Fin 2 × ℕ => some q)
    (encPair (encFinite (Fin 2)) encNat) encReq2
      fun q => (encPair (encFinite (Fin 2)) encNat q).length :=
  budget_optionSome (budget_id (.refl _))

/-- The child and the place of a request of one of two operands. -/
private def slot2 (q : Fin 2 × ℕ) : Bool × ℕ := (decide (q.1 = 1), q.2)

private theorem slot2_space : ComputableInSpace slot2 (encPair (encFinite (Fin 2)) encNat)
    (encPair encBool encNat) fun q => (encPair (encFinite (Fin 2)) encNat q).length :=
  budget_prod (budget_finite (fun i : Fin 2 => decide (i = 1)) (fst _ _)) (snd _ _)

private abbrev encReqN : Option (ℕ × ℕ) ↪ List Bool := encOption (encPair encNat encNat)

private theorem reqN_space : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat)
    encReqN fun q => (encPair encNat encNat q).length :=
  budget_optionSome (budget_id (.refl _))

/-- The child and the place of a request of an operand with a number. -/
private def slotN (q : ℕ × ℕ) : Bool × ℕ := (decide (q.1 = 1), q.2)

private theorem slotN_space : ComputableInSpace slotN (encPair encNat encNat)
    (encPair encBool encNat) fun q => (encPair encNat encNat q).length :=
  budget_prod (budget_natEq (fst _ _) (budget_const 1)) (snd _ _)

private theorem reqB_space : ComputableInSpace (fun q : Bool × ℕ => some q)
    (encPair encBool encNat) encNumReq fun q => (encPair encBool encNat q).length :=
  budget_optionSome (budget_id (.refl _))

private theorem addPar_space (v r : ℕ) : ComputableInSpace (fun x : ℕ × ℕ => (x.1, v, r, 2))
    encNumPar encSumDigPar fun x => (encNumPar x).length :=
  budget_prod place_space (budget_prod (budget_const v) (budget_prod (budget_const r)
    (budget_const 2)))

/-- The procedure of a scaled sum. -/
private noncomputable def addProc (v r : ℕ) : NodeProc :=
  slotProc (sumProc encDig reqN_space) (fun x => (x.1, v, r, 2)) (addPar_space v r) slotN
    slotN_space

/-- The procedure of a product. -/
private noncomputable def prodProc : NodeProc :=
  slotProc (mulProc encDig req2_space) (fun x => x.1) (fst encUnary encUnary) slot2 slot2_space

/-- The procedure of a maximum or a minimum. -/
private noncomputable def pickProc (A : DigitAutomaton 2 Dig (Cmp × ZMod 256 × ZMod 256)) :
    NodeProc :=
  slotProc (A.proc encReq2 encDig toDig zeroDig req2_space) (fun x => x.1) place_space slot2
    slot2_space

/-- The procedure of a reciprocal. -/
private noncomputable def invProc : NodeProc :=
  slotProc (recipProc encDig reqB_space) (fun x => x.1) place_space (fun q => q)
    (budget_id (.refl _))

/-- The procedure of the average inside of a reciprocal. -/
private noncomputable def avgProc : NodeProc :=
  slotProc (halfProc encDig req2_space) (fun x => x.1) place_space slot2 slot2_space

private theorem swap_space : ComputableInSpace (fun x : ℕ × ℕ => (x.2, x.1)) encNumPar encNumPar
    fun x => (encNumPar x).length := budget_prod (snd _ _) (fst _ _)

private theorem slotU_space : ComputableInSpace (fun j : ℕ => (false, j)) encNat
    (encPair encBool encNat) fun j => (encNat j).length :=
  budget_prod (budget_const false) (budget_id (.refl _))

/-- The procedure of the constant coefficient. -/
private noncomputable def coeffProc (p : Proc encNumPar (encOption encNat) encDig encDig) :
    NodeProc :=
  slotProc p (fun x => (x.2, x.1)) swap_space (fun j => (false, j)) slotU_space

private theorem run_constProc {σ : Type} {oracle : Option (Bool × ℕ) → σ → Dig × σ} (p q : ℕ)
    (x : ℕ × ℕ) (s : σ) : ((constProc p q).script x).run oracle s =
      (constDig p q x.1, (oracle none s).2) := rfl

private theorem run_negProc {σ : Type} {oracle : Option (Bool × ℕ) → σ → Dig × σ}
    (x : ℕ × ℕ) (s : σ) : (negProc.script x).run oracle s =
      (negDig (oracle (some (false, x.1)) s).1, (oracle (some (false, x.1)) s).2) := rfl

/-- Whether a place is after the early prefix. -/
private def isLate (x : ℕ × ℕ) : Bool := decide (recipCutoff x.2 < x.1)

private theorem isLate_space : ComputableInSpace isLate encNumPar encBool
    fun x => (encNumPar x).length :=
  budget_natLt (budget_cutoff (snd encUnary encUnary)).1 place_space

/-- The procedure of the rest of a stream after the early prefix. -/
private noncomputable def restProc : NodeProc :=
  Proc.ask (fun x => if isLate x then some (false, x.1) else none)
    (fun x => if isLate x.1 then x.2 else zeroDig)
    (budget_ite isLate_space
      (budget_optionSome (budget_prod (budget_const false) place_space)) (budget_const none))
    (budget_ite (budget_comp_linear isLate_space (fst encNumPar encDig)) (snd encNumPar encDig)
      (budget_const zeroDig))

private theorem run_restProc {σ : Type} {oracle : Option (Bool × ℕ) → σ → Dig × σ}
    (x : ℕ × ℕ) (s : σ) : (restProc.script x).run oracle s =
      (if isLate x then (oracle (if isLate x then some (false, x.1) else none) s).1 else zeroDig,
        (oracle (if isLate x then some (false, x.1) else none) s).2) := rfl

namespace NumNode

variable {ι : Type}

/-- **The procedure of a node.** That of a leaf is not used. -/
noncomputable def proc : NumNode ι → NodeProc
  | main (.leaf _) => constProc 0 1
  | main (.const p q) => constProc p q
  | main (.neg _) => negProc
  | main (.add v r _ _) => addProc v r
  | main (.mul _ _) => prodProc
  | main (.maximum _ _) => pickProc maxAut
  | main (.minimum _ _) => pickProc minAut
  | main (.recip _) => invProc
  | half _ => avgProc
  | prod _ => prodProc
  | alpha _ => coeffProc (alphaProc encDig some_space)
  | beta _ => coeffProc (betaProc encDig some_space)
  | suffix _ => restProc

end NumNode

/-! ### The digits -/

private theorem run_eq_of_pure {Q R σ : Type} {f : Q → Dig} {oracle : Q → σ → Dig × σ} {s : σ}
    (h : ∀ q, oracle q s = (f q, s)) (p : Script Q Dig R) :
    p.run oracle s = ((p.run (fun q (u : Unit) => (f q, u)) ()).1, s) := by
  induction p with
  | pure r => rfl
  | liftBind q next ih =>
    change Script.run oracle (next (oracle q s).1) (oracle q s).2 = _
    rw [h]
    exact ih (f q)

namespace NumCtx

variable {ι : Type}

/-- Run the node procedures, answering each request recursively and threading the state through
the leaf reader. An absent request returns zero and preserves the state. -/
noncomputable def run {σ : Type} (read : ι → ℕ → σ → Dig × σ) (c : NumCtx ι) (s : σ) : Dig × σ :=
  match c.node.leaf? with
  | some i => read i c.place s
  | none => (c.node.proc.script (c.place, c.outer)).run (fun q state =>
      match _h : q.bind c.step with
      | none => (zeroDig, state)
      | some c' => run read c' state) s
termination_by c.node.depth
decreasing_by
  obtain ⟨q, -, hq⟩ := Option.bind_eq_some_iff.1 _h
  exact depth_step_lt hq

/-- At an internal node the run executes its procedure with the recursive child answers. -/
theorem run_node {σ : Type} (read : ι → ℕ → σ → Dig × σ) {c : NumCtx ι}
    (hc : c.node.leaf? = none) (s : σ) :
    run read c s = (c.node.proc.script (c.place, c.outer)).run (fun q state =>
      (q.bind c.step).elim (zeroDig, state) fun next => run read next state) s := by
  rw [run, hc]
  apply congrArg (fun oracle => (c.node.proc.script (c.place, c.outer)).run oracle s)
  funext q state
  cases q.bind c.step <;> rfl

/-- At a leaf the run returns the reader's digit and updated state. -/
theorem run_leaf {σ : Type} (read : ι → ℕ → σ → Dig × σ) {c : NumCtx ι} {i : ι}
    (hc : c.node.leaf? = some i) (s : σ) : run read c s = read i c.place s := by
  rw [run, hc]

/-- The digit of a node from the digits of its leaves. -/
noncomputable def dig (x : ι → ℕ → Dig) (c : NumCtx ι) : Dig :=
  (run (fun i j (u : Unit) => (x i j, u)) c ()).1

/-- The answers to the requests of a digit. -/
noncomputable def answer (x : ι → ℕ → Dig) (c : NumCtx ι) (q : Option (Bool × ℕ)) : Dig :=
  (q.bind c.step).elim zeroDig (dig x)

theorem answer_none (x : ι → ℕ → Dig) (c : NumCtx ι) : answer x c none = zeroDig := by rfl

theorem answer_some (x : ι → ℕ → Dig) (c : NumCtx ι) {q : Bool × ℕ} {c' : NumCtx ι}
    (h : c.step q = some c') : answer x c (some q) = dig x c' := by
  rw [answer, Option.bind_some, h, Option.elim_some]

/-- The digit of a leaf. -/
theorem dig_leaf (x : ι → ℕ → Dig) (i : ι) (t k : ℕ) : dig x ⟨.main (.leaf i), t, k⟩ = x i t := by
  rw [dig, run]
  rfl

/-- **The runs of the procedures**: a procedure computes the digit, if the requests are answered by
the digits that they mean. -/
theorem run_proc (x : ι → ℕ → Dig) {c : NumCtx ι} (hc : c.node.leaf? = none) {σ : Type}
    {oracle : Option (Bool × ℕ) → σ → Dig × σ} {s : σ}
    (h : ∀ q, oracle q s = (answer x c q, s)) :
    (c.node.proc.script (c.place, c.outer)).run oracle s = (dig x c, s) := by
  rw [run_eq_of_pure h, dig, run, hc]
  refine Prod.ext ?_ rfl
  dsimp only
  refine congrArg (fun o => ((c.node.proc.script (c.place, c.outer)).run o ()).1) ?_
  funext q u
  refine Prod.ext ?_ rfl
  dsimp only [answer]
  split <;> rename_i h' <;> rw [h'] <;> cases u <;> rfl

/-- A reader that supplies the specified leaf digits and restores the state yields the
specified digit for the whole expression and also restores the state. -/
theorem run_eq_dig {σ : Type} {s : σ} {read : ι → ℕ → σ → Dig × σ} (x : ι → ℕ → Dig)
    (hread : ∀ i j, read i j s = (x i j, s)) (c : NumCtx ι) :
    run read c s = (dig x c, s) := by
  induction hn : c.node.depth using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rw [run]
    split <;> rename_i hl
    · rw [dig, run, hl]
      exact hread _ _
    · apply run_proc x hl
      intro q
      unfold answer
      split <;> rename_i he <;> rw [he]
      · rfl
      · obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.1 he
        exact ih _ (hn ▸ depth_step_lt hr) _ rfl

end NumCtx

/-! ### Correctness -/

section Correct

variable {ι : Type} (x : ι → ℕ → Dig)

/-- The digit as the run with the answers. -/
private theorem run_answer {c : NumCtx ι} (hc : c.node.leaf? = none) :
    (c.node.proc.script (c.place, c.outer)).run (fun q (u : Unit) => (c.answer x q, u)) () =
      (c.dig x, ()) :=
  NumCtx.run_proc x hc fun _ => rfl

/-- The digits of a node as a stream. -/
private noncomputable def strm (n : NumNode ι) (k : ℕ) : ℕ → Dig := fun t => NumCtx.dig x ⟨n, t, k⟩

private theorem answer_child {n m : NumNode ι} {b : Bool} (h : n.child b = some m) (t k j : ℕ) :
    NumCtx.answer x ⟨n, t, k⟩ (some (b, j)) = strm x m (n.outer b t k) j := by
  refine NumCtx.answer_some x _ ?_
  simp only [NumCtx.step, h, Option.map_some]

private theorem zeroDig_val : zeroDig.val = 0 := rfl

private theorem negDig_val (d : Dig) : (negDig d).val = -d.val := by
  have h₁ := d.property.1
  have h₂ := d.property.2
  simp only [negDig, toDig]
  omega

/-- Negating each signed digit negates the value of the stream. -/
theorem streamVal_negDig (x : ℕ → Dig) :
    (streamVal fun t => (negDig (x t)).val) = -streamVal (fun t => (x t).val) := by
  simp only [negDig_val, streamVal, Int.cast_neg, neg_div, tsum_neg]

private theorem constDig_val {p q : ℕ} (hp : p ≤ q) (hq : 0 < q) (t : ℕ) :
    (constDig p q t).val = ratStream ((p : ℚ) / q) t := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hr : |(p : ℚ) / q| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hq']
    exact_mod_cast hp
  have happ (t : ℕ) : ((2 ^ t * p / q : ℕ) : ℤ) = ratApprox ((p : ℚ) / q) t := by
    rw [ratApprox, show (2 : ℚ) ^ t * ((p : ℚ) / q) = ((2 ^ t * p : ℤ) : ℚ) / (q : ℚ) by
      push_cast; ring, Rat.floor_intCast_div_natCast]
    push_cast
    rfl
  rw [← toDig_val (ratStream_isSignedStream hr t), constDig, natDig]
  congr 2
  rcases t with _ | t
  · simp [ratStream, diffDigit, ← happ]
  · simp [ratStream, diffDigit, ← happ]

/-- The digits of a nonnegative rational in the unit interval represent that rational. -/
theorem streamVal_constDig {p q : ℕ} (hp : p ≤ q) (hq : 0 < q) :
    (streamVal fun t => (constDig p q t).val) = (p : ℝ) / q := by
  rw [show (fun t => (constDig p q t).val) = ratStream ((p : ℚ) / q) from
    funext (constDig_val hp hq), streamVal_ratStream]
  · push_cast
    rfl
  · have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    rw [abs_of_nonneg (by positivity), div_le_one hq']
    exact_mod_cast hp

private theorem argSigned (e : NumExpr ι) :
    IsSignedStream fun j => (strm x (.main e) 0 j).val := isSignedStream_val _

section Recip

variable {e : NumExpr ι}

/-- The argument of a reciprocal is in the interval `[1 / 4, 1]`. -/
private def InRange (e : NumExpr ι) : Prop :=
  (streamVal fun j => (strm x (.main e) 0 j).val) ∈ Set.Icc (1 / 4 : ℝ) 1

private theorem intPrefix_pos (he : InRange x e) (k : ℕ) :
    0 < intPrefix (fun j => (strm x (.main e) 0 j).val) (recipCutoff k) := by
  have h := (recipPrefixRat_mem_Icc (argSigned x e) he k).1
  rw [recipPrefixRat] at h
  have hpow : (0 : ℝ) < 2 ^ recipCutoff k := by positivity
  push_cast at h
  rw [le_div_iff₀ hpow] at h
  have : (0 : ℝ) < intPrefix (fun j => (strm x (.main e) 0 j).val) (recipCutoff k) := by
    nlinarith
  exact_mod_cast this

private theorem dig_alpha (he : InRange x e) (t k : ℕ) : NumCtx.dig x ⟨.alpha e, t, k⟩ =
    toDig (ratStream (recipAlpha (fun j => (strm x (.main e) 0 j).val) k) t) := by
  have h := run_answer x (c := ⟨.alpha e, t, k⟩) rfl
  have hr := run_alphaProc (oracle := fun q (u : Unit) =>
    (NumCtx.answer x ⟨.alpha e, t, k⟩ (q.map fun j => (false, j)), u)) (s := ())
    (x := strm x (.main e) 0) encDig some_space
    (fun j => Prod.ext (answer_child x (n := .alpha e) (b := false) rfl t k j) rfl) rfl k t
    (intPrefix_pos x he k) (abs_recipAlpha_le_one (argSigned x e) he k)
  have h' := (run_slotProc _ swap_space slotU_space (t, k) ()).symm.trans h
  exact (congrArg Prod.fst (hr.symm.trans h')).symm

private theorem dig_beta (he : InRange x e) (t k : ℕ) : NumCtx.dig x ⟨.beta e, t, k⟩ =
    toDig (ratStream (recipBeta (fun j => (strm x (.main e) 0 j).val) k) t) := by
  have h := run_answer x (c := ⟨.beta e, t, k⟩) rfl
  have hr := run_betaProc (oracle := fun q (u : Unit) =>
    (NumCtx.answer x ⟨.beta e, t, k⟩ (q.map fun j => (false, j)), u)) (s := ())
    (x := strm x (.main e) 0) encDig some_space
    (fun j => Prod.ext (answer_child x (n := .beta e) (b := false) rfl t k j) rfl) rfl k t
    (intPrefix_pos x he k) (abs_recipBeta_le_one (argSigned x e) he k)
  have h' := (run_slotProc _ swap_space slotU_space (t, k) ()).symm.trans h
  exact (congrArg Prod.fst (hr.symm.trans h')).symm

private theorem dig_suffix (t k : ℕ) : (NumCtx.dig x ⟨.suffix e, t, k⟩).val =
    suffixStream (fun j => (strm x (.main e) 0 j).val) (recipCutoff k) t := by
  have h := run_answer x (c := ⟨.suffix e, t, k⟩) rfl
  have hr := (run_restProc (oracle := fun q (u : Unit) =>
    (NumCtx.answer x ⟨.suffix e, t, k⟩ q, u)) (t, k) ()).symm.trans h
  refine (congrArg (fun y => Subtype.val (Prod.fst y)) hr).symm.trans ?_
  by_cases hk : t ≤ recipCutoff k
  · have hl : isLate (t, k) = false := decide_eq_false (by simpa using hk)
    simp only [hl, Bool.false_eq_true, ↓reduceIte, suffixStream, hk, zeroDig_val]
  · have hl : isLate (t, k) = true := decide_eq_true (by simpa using hk)
    simp only [hl, ↓reduceIte, suffixStream, hk]
    exact congrArg Subtype.val (answer_child x (n := .suffix e) (b := false) rfl t k t)

private theorem abs_prod_le (he : InRange x e) (k : ℕ) :
    |(streamVal fun j => (strm x (.beta e) k j).val) *
      streamVal fun j => (strm x (.suffix e) k j).val| ≤ 1 := by
  have hβ := abs_recipBeta_le_one (argSigned x e) he k
  have h₁ : (fun j => (strm x (.beta e) k j).val) =
      ratStream (recipBeta (fun j => (strm x (.main e) 0 j).val) k) := funext fun j => by
    rw [strm, dig_beta x he]
    exact toDig_val (ratStream_isSignedStream hβ j)
  have h₂ : (fun j => (strm x (.suffix e) k j).val) =
      suffixStream (fun j => (strm x (.main e) 0 j).val) (recipCutoff k) :=
    funext fun j => dig_suffix x j k
  rw [h₁, h₂, streamVal_ratStream hβ, streamVal_suffixStream (isSignedStream_val _),
    ← recipPrefixRat_cast, abs_mul]
  have hβ' : |((recipBeta (fun j => (strm x (.main e) 0 j).val) k : ℚ) : ℝ)| ≤ 1 := by
    exact_mod_cast hβ
  have ht := abs_tail_recipCutoff_le (argSigned x e) k
  exact (mul_le_mul hβ' (ht.trans (by norm_num)) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem dig_prod (he : InRange x e) (t k : ℕ) :
    (NumCtx.dig x ⟨.prod e, t, k⟩).val =
      recipProdStream (fun j => (strm x (.main e) 0 j).val) k t := by
  have h := run_answer x (c := ⟨.prod e, t, k⟩) rfl
  have hr := run_mulProc (oracle := fun q (u : Unit) =>
    (NumCtx.answer x ⟨.prod e, t, k⟩ (q.map slot2), u)) (s := ())
    (x := strm x (.beta e) k) (y := strm x (.suffix e) k) encDig req2_space
    (fun j => Prod.ext (answer_child x (n := .prod e) (b := false) rfl t k j) rfl)
    (fun j => Prod.ext (answer_child x (n := .prod e) (b := true) rfl t k j) rfl) rfl t
    (abs_prod_le x he k)
  have h' := (run_slotProc _ (fst encUnary encUnary) slot2_space (t, k) ()).symm.trans h
  have hd := (congrArg Prod.fst (hr.symm.trans h')).symm
  have h₁ : (fun j => (strm x (.beta e) k j).val) =
      ratStream (recipBeta (fun j => (strm x (.main e) 0 j).val) k) := funext fun j => by
    rw [strm, dig_beta x he]
    exact toDig_val (ratStream_isSignedStream
      (abs_recipBeta_le_one (argSigned x e) he k) j)
  have h₂ : (fun j => (strm x (.suffix e) k j).val) =
      suffixStream (fun j => (strm x (.main e) 0 j).val) (recipCutoff k) :=
    funext fun j => dig_suffix x j k
  rw [h₁, h₂] at hd
  refine (congrArg Subtype.val hd).trans ?_
  exact toDig_val (recipProdStream_isSignedStream (argSigned x e) he k t)

private theorem dig_half (he : InRange x e) (t k : ℕ) :
    (NumCtx.dig x ⟨.half e, t, k⟩).val =
      recipHalfStream (fun j => (strm x (.main e) 0 j).val) k t := by
  have hα := abs_recipAlpha_le_one (argSigned x e) he k
  let y : Fin 2 → ℕ → Dig := ![strm x (.alpha e) k, strm x (.prod e) k]
  have h₁ : (fun j => (y 0 j).val) =
      ratStream (recipAlpha (fun j => (strm x (.main e) 0 j).val) k) := funext fun j => by
    change (strm x (.alpha e) k j).val = _
    rw [strm, dig_alpha x he]
    exact toDig_val (ratStream_isSignedStream hα j)
  have h₂ : (fun j => (y 1 j).val) =
      recipProdStream (fun j => (strm x (.main e) 0 j).val) k :=
    funext fun j => dig_prod x he j k
  have h := run_answer x (c := ⟨.half e, t, k⟩) rfl
  have hr := run_halfProc (oracle := fun q (u : Unit) =>
    (NumCtx.answer x ⟨.half e, t, k⟩ (q.map slot2), u)) (s := ()) (x := y) encDig req2_space
    (fun i j => by
      fin_cases i
      · exact Prod.ext (answer_child x (n := .half e) (b := false) rfl t k j) rfl
      · exact Prod.ext (answer_child x (n := .half e) (b := true) rfl t k j) rfl) rfl t (by
      rw [h₁, h₂, streamVal_ratStream hα, streamVal_recipProdStream (argSigned x e) he,
        recipPrefixRat_cast, ← streamVal_suffixStream (isSignedStream_val _), abs_div, abs_two,
        div_le_one zero_lt_two]
      have hp := abs_prod_le x he k
      rw [show (fun j => (strm x (.beta e) k j).val) =
        ratStream (recipBeta (fun j => (strm x (.main e) 0 j).val) k) from funext fun j => by
          rw [strm, dig_beta x he]
          exact toDig_val (ratStream_isSignedStream
            (abs_recipBeta_le_one (argSigned x e) he k) j),
        show (fun j => (strm x (.suffix e) k j).val) =
          suffixStream (fun j => (strm x (.main e) 0 j).val) (recipCutoff k) from
            funext fun j => dig_suffix x j k,
        streamVal_ratStream (abs_recipBeta_le_one (argSigned x e) he k)] at hp
      have hα' : |((recipAlpha (fun j => (strm x (.main e) 0 j).val) k : ℚ) : ℝ)| ≤ 1 := by
        exact_mod_cast hα
      exact (abs_add_le _ _).trans (by linarith))
  have h' := (run_slotProc _ place_space slot2_space (t, k) ()).symm.trans h
  have hd := (congrArg Prod.fst (hr.symm.trans h')).symm
  rw [h₁, h₂] at hd
  refine (congrArg Subtype.val hd).trans ?_
  exact toDig_val (recipHalfStream_isSignedStream (argSigned x e) he k t)

private theorem dig_recip (he : InRange x e) (t k : ℕ) :
    (NumCtx.dig x ⟨.main (.recip e), t, k⟩).val =
      recip64Stream (fun j => (strm x (.main e) 0 j).val) t := by
  have h := run_answer x (c := ⟨.main (.recip e), t, k⟩) rfl
  have hr := run_recipProc (oracle := fun q (u : Unit) =>
    (NumCtx.answer x ⟨.main (.recip e), t, k⟩ (q.map fun q => q), u)) (s := ())
    (x := strm x (.main e) 0) (y := strm x (.half e) t) (y' := strm x (.half e) (t - 1))
    encDig reqB_space
    (fun j => Prod.ext (answer_child x (n := .main (.recip e)) (b := false) rfl t k j) rfl)
    (fun j => Prod.ext (answer_child x (n := .main (.recip e)) (b := true) rfl t k j) rfl) rfl t
    (funext fun j => dig_half x he j t) (funext fun j => dig_half x he j (t - 1)) he
  have h' := (run_slotProc _ place_space (budget_id (.refl _)) (t, k) ()).symm.trans h
  refine (congrArg Subtype.val (congrArg Prod.fst (hr.symm.trans h')).symm).trans ?_
  exact toDig_val (recip64Stream_isSignedStream (argSigned x e) he t)

end Recip

private theorem streamVal_mul {n : NumNode ι} {a b : NumExpr ι} (hp : n.proc = prodProc)
    (hn : n.leaf? = none) (h₀ : n.child false = some (.main a)) (h₁ : n.child true = some (.main b))
    (ho : ∀ c t k, n.outer c t k = 0) {u w : ℝ}
    (ha : (streamVal fun t => (strm x (.main a) 0 t).val) = u)
    (hb : (streamVal fun t => (strm x (.main b) 0 t).val) = w) (hu : |u * w| ≤ 1) (k : ℕ) :
    (streamVal fun t => (strm x n k t).val) = u * w := by
  have hv : |(streamVal fun t => (strm x (.main a) 0 t).val) *
      streamVal fun t => (strm x (.main b) 0 t).val| ≤ 1 := by rwa [ha, hb]
  have hd (t : ℕ) : strm x n k t = toDig (diffDigit (mulApprox
      (fun j => (strm x (.main a) 0 j).val) fun j => (strm x (.main b) 0 j).val) t) := by
    have h := run_answer x (c := ⟨n, t, k⟩) hn
    have hr := run_mulProc (oracle := fun q (u : Unit) =>
      (NumCtx.answer x ⟨n, t, k⟩ (q.map slot2), u)) (s := ())
      (x := strm x (.main a) 0) (y := strm x (.main b) 0) encDig req2_space
      (fun j => Prod.ext ((answer_child x h₀ t k j).trans (by rw [ho])) rfl)
      (fun j => Prod.ext ((answer_child x h₁ t k j).trans (by rw [ho])) rfl) rfl t hv
    dsimp only at h
    rw [hp] at h
    have h' := (run_slotProc _ (fst encUnary encUnary) slot2_space (t, k) ()).symm.trans h
    exact (congrArg Prod.fst (hr.symm.trans h')).symm
  rw [funext hd, streamVal_toDig_diffDigit hv (mulApprox_isScaledApprox (isSignedStream_val _)
    (isSignedStream_val _)), ha, hb]

private theorem strm_sel {A : DigitAutomaton 2 Dig (Cmp × ZMod 256 × ZMod 256)} {n : NumNode ι}
    {a b : NumExpr ι} (hp : n.proc = pickProc A)
    (hn : n.leaf? = none) (h₀ : n.child false = some (.main a)) (h₁ : n.child true = some (.main b))
    (ho : ∀ c t k, n.outer c t k = 0) (k t : ℕ) :
    strm x n k t = toDig (A.digit ![strm x (.main a) 0, strm x (.main b) 0] t) := by
  have h := run_answer x (c := ⟨n, t, k⟩) hn
  have hr := A.run_proc (oracle := fun q (u : Unit) =>
    (NumCtx.answer x ⟨n, t, k⟩ (q.map slot2), u)) (s := ()) encReq2 encDig toDig zeroDig req2_space
    ![strm x (.main a) 0, strm x (.main b) 0]
    (fun i j => by
      fin_cases i
      · exact Prod.ext ((answer_child x h₀ t k j).trans (by rw [ho]; rfl)) rfl
      · exact Prod.ext ((answer_child x h₁ t k j).trans (by rw [ho]; rfl)) rfl) rfl t
  dsimp only at h
  rw [hp] at h
  have h' := (run_slotProc _ place_space slot2_space (t, k) ()).symm.trans h
  exact (congrArg Prod.fst (hr.symm.trans h')).symm

private theorem dig_add {v r : ℕ} {a b : NumExpr ι} (hr : 1 ≤ r) {u w : ℝ}
    (ha : (streamVal fun t => (strm x (.main a) 0 t).val) = u)
    (hb : (streamVal fun t => (strm x (.main b) 0 t).val) = w)
    (hu : |2 ^ v / 2 ^ r * (u + w)| ≤ 1) (k : ℕ) :
    (streamVal fun t => (strm x (.main (.add v r a b)) k t).val) = 2 ^ v / 2 ^ r * (u + w) := by
  let y : ℕ → ℕ → Dig := fun i => strm x (.main (bif decide (i = 1) then b else a)) 0
  have hsum : (∑ i ∈ Finset.range 2, streamVal fun j => (y i j).val) = u + w := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, ← ha, ← hb]
    rfl
  have hv : |(2 : ℝ) ^ v / 2 ^ r * ∑ i ∈ Finset.range 2, streamVal fun j => (y i j).val| ≤ 1 := by
    rwa [hsum]
  have hN : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hd (t : ℕ) : strm x (.main (.add v r a b)) k t =
      sumDigits y 2 v r t := by
    have h := run_answer x (c := ⟨.main (.add v r a b), t, k⟩) rfl
    have hr := run_sumProc (oracle := fun q (u : Unit) =>
      (NumCtx.answer x ⟨.main (.add v r a b), t, k⟩ (q.map slotN), u)) (s := ())
      (x := y) encDig reqN_space (t, v, r, 2)
      (fun i _ j => Prod.ext (answer_child x (n := .main (.add v r a b)) (b := decide (i = 1)) rfl
        t k j) rfl) rfl hN hv
    have h' := (run_slotProc _ (addPar_space v r) slotN_space (t, k) ()).symm.trans h
    exact (congrArg Prod.fst (hr.symm.trans h')).symm
  rw [funext hd, streamVal_sumDigits y hN hv, hsum]

/-- **The digits of an expression form a stream of its value**, for all digit streams of the leaves
for which the expression is normalized. -/
theorem NumExpr.streamVal_dig {e : NumExpr ι}
    (he : e.Valid fun i => streamVal fun j => (x i j).val) (k : ℕ) :
    (streamVal fun t => (NumCtx.dig x ⟨.main e, t, k⟩).val) =
      e.eval fun i => streamVal fun j => (x i j).val := by
  change (streamVal fun t => (strm x (.main e) k t).val) = _
  induction e generalizing k with
  | leaf i =>
    have h (t : ℕ) : strm x (.main (.leaf i)) k t = x i t := NumCtx.dig_leaf x i t k
    simp only [h]
    rfl
  | const p q =>
    obtain ⟨hp, hq⟩ := he
    have hd (t : ℕ) : strm x (.main (.const p q)) k t = constDig p q t := by
      have h := run_answer x (c := ⟨.main (.const p q), t, k⟩) rfl
      have hr := (run_constProc (oracle := fun q' (u : Unit) =>
        (NumCtx.answer x ⟨.main (.const p q), t, k⟩ q', u)) p q (t, k) ()).symm.trans h
      exact (congrArg Prod.fst hr).symm
    rw [funext hd]
    exact streamVal_constDig hp hq
  | neg a ih =>
    have hd (t : ℕ) : (strm x (.main (.neg a)) k t).val = -(strm x (.main a) 0 t).val := by
      have h := run_answer x (c := ⟨.main (.neg a), t, k⟩) rfl
      have hr := (run_negProc (oracle := fun q (u : Unit) =>
        (NumCtx.answer x ⟨.main (.neg a), t, k⟩ q, u)) (t, k) ()).symm.trans h
      refine (congrArg (fun y => Subtype.val (Prod.fst y)) hr).symm.trans ?_
      refine (negDig_val _).trans ?_
      exact congrArg (fun d : Dig => -d.val)
        (answer_child x (n := .main (.neg a)) (b := false) rfl t k t)
    rw [funext hd, NumExpr.eval, ← ih he 0, streamVal, streamVal, ← tsum_neg]
    refine tsum_congr fun j => ?_
    push_cast
    ring
  | add v r a b iha ihb =>
    obtain ⟨ha, hb, hr, hv⟩ := he
    exact dig_add x hr (iha ha 0) (ihb hb 0) hv k
  | mul a b iha ihb =>
    have hv := NumExpr.abs_eval_le_one he
    exact streamVal_mul x rfl rfl rfl rfl (fun _ _ _ => rfl) (iha he.1 0) (ihb he.2 0) hv k
  | maximum a b iha ihb =>
    have ha := iha he.1 0
    have hb := ihb he.2 0
    obtain ⟨h₁, h₂⟩ := maxAut_spec ![strm x (.main a) 0, strm x (.main b) 0] fun i => by
      fin_cases i
      · exact (congrArg abs ha).trans_le (NumExpr.abs_eval_le_one he.1)
      · exact (congrArg abs hb).trans_le (NumExpr.abs_eval_le_one he.2)
    rw [funext fun t => (congrArg Subtype.val (strm_sel x (n := .main (.maximum a b)) (a := a)
      (b := b) rfl rfl rfl rfl (fun _ _ _ => rfl) k t)).trans (h₁ t), h₂]
    exact congrArg₂ max ha hb
  | minimum a b iha ihb =>
    have ha := iha he.1 0
    have hb := ihb he.2 0
    obtain ⟨h₁, h₂⟩ := minAut_spec ![strm x (.main a) 0, strm x (.main b) 0] fun i => by
      fin_cases i
      · exact (congrArg abs ha).trans_le (NumExpr.abs_eval_le_one he.1)
      · exact (congrArg abs hb).trans_le (NumExpr.abs_eval_le_one he.2)
    rw [funext fun t => (congrArg Subtype.val (strm_sel x (n := .main (.minimum a b)) (a := a)
      (b := b) rfl rfl rfl rfl (fun _ _ _ => rfl) k t)).trans (h₁ t), h₂]
    exact congrArg₂ min ha hb
  | recip a ih =>
    obtain ⟨ha, hmem⟩ := he
    rw [← ih ha 0] at hmem
    refine (congrArg streamVal (funext fun t => dig_recip x (e := a) hmem t k)).trans ?_
    rw [streamVal_recip64Stream (isSignedStream_val _) hmem, ih ha 0]
    rfl

end Correct

/-! ### The saved frames -/

namespace NumNode

variable {ι : Type}

/-- A constant for the frames of all procedures. -/
noncomputable def frameConst : ℕ :=
  8 * Nat.card (DigitAutomaton.Store 2 Dig (Cmp × ZMod 256 × ZMod 256)) + 2 * Nat.card Dig + 3000

/-- The part of a saved frame that the clock does not pay. -/
noncomputable def slack : NumNode ι → ℕ
  | main (.add v r _ _) => frameConst + 10 * r + 64 * v
  | _ => frameConst

/-- The increase of the clock at a request. -/
@[expose] def gap : NumNode ι → ℕ
  | main (.add v _ _ _) => v + 20
  | _ => 20

private theorem frameConst_le_slack (n : NumNode ι) : frameConst ≤ n.slack := by
  rcases n with e | _ | _ | _ | _ | _
  · rcases e with i | ⟨p, q⟩ | a | ⟨v, r, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | a <;>
      simp only [slack, le_refl]
    omega
  all_goals exact le_rfl

private theorem le_gap (n : NumNode ι) : 20 ≤ n.gap := by
  rcases n with e | _ | _ | _ | _ | _
  · rcases e with i | ⟨p, q⟩ | a | ⟨v, r, a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | a <;>
      simp only [gap, le_refl]
    omega
  all_goals exact le_rfl

private theorem length_encDig (d : Dig) : (encDig d).length ≤ Nat.card Dig :=
  (length_encFinite_lt d).le

private theorem le_frameConst : 2 * Nat.card Dig + 3000 ≤ frameConst ∧
    8 * Nat.card (DigitAutomaton.Store 2 Dig (Cmp × ZMod 256 × ZMod 256)) + 3000 ≤ frameConst := by
  unfold frameConst
  omega

private theorem saves_prodProc_some {t k : ℕ} {z : prodProc.Z} {b : Bool} {j : ℕ}
    (h : prodProc.Saves (t, k) z (some (b, j))) : j ≤ t + 16 ∧
      (prodProc.enc z).length ≤ 20 * (t + 16 - j) + 2 * Nat.card Dig + 500 := by
  obtain ⟨z₀, ⟨i, j'⟩, hz, hq, hl⟩ := saves_slotProc_some h
  simp only [slot2, Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  exact ⟨place_le_of_saves_mulProc encDig req2_space length_encDig hz,
    hl.trans_le (length_mulProc_le encDig req2_space length_encDig hz)⟩

private theorem saves_pickProc_some {A : DigitAutomaton 2 Dig (Cmp × ZMod 256 × ZMod 256)}
    {t k : ℕ} {z : (pickProc A).Z} {b : Bool} {j : ℕ}
    (h : (pickProc A).Saves (t, k) z (some (b, j))) : j ≤ t + 4 ∧
      ((pickProc A).enc z).length ≤ 4 * (t + 4 - j) +
        8 * Nat.card (DigitAutomaton.Store 2 Dig (Cmp × ZMod 256 × ZMod 256)) + 24 := by
  obtain ⟨z₀, ⟨i, j'⟩, hz, hq, hl⟩ := saves_slotProc_some h
  simp only [slot2, Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  have h₁ := A.length_saves_le encReq2 encDig toDig zeroDig req2_space t z₀ i j hz
  have h₂ := length_encNat_le_self (t + 4 - j)
  refine ⟨A.place_le_of_saves encReq2 encDig toDig zeroDig req2_space hz, hl.trans_le ?_⟩
  omega

private theorem saves_coeffProc_some {p : Proc encNumPar (encOption encNat) encDig encDig}
    {t k : ℕ} {z : (coeffProc p).Z} {b : Bool} {j : ℕ}
    (h : (coeffProc p).Saves (t, k) z (some (b, j))) : ∃ z₀, p.Saves (k, t) z₀ (some j) ∧
      ((coeffProc p).enc z).length = (p.enc z₀).length := by
  obtain ⟨z₀, j', hz, hq, hl⟩ := saves_slotProc_some h
  simp only [Prod.mk.injEq] at hq
  obtain ⟨-, rfl⟩ := hq
  exact ⟨z₀, hz, hl⟩

private theorem length_unit (u : Unit) : (encUnit u).length = 0 := rfl

/-- The saved frame is paid by the decrease of the clock. The requested digit place and the
child's clock may exceed the caller's clock by at most the node's gap. -/
theorem length_saves_some_le {n : NumNode ι} {t k : ℕ} {z : n.proc.Z} {q : Bool × ℕ}
    (h : n.proc.Saves (t, k) z (some q)) : ∃ c' : NumCtx ι,
      (⟨n, t, k⟩ : NumCtx ι).step q = some c' ∧
      (n.proc.enc z).length + 64 * c'.clock ≤ n.slack + 64 * n.clock t k ∧
      max q.2 c'.clock ≤ n.clock t k + n.gap := by
  obtain ⟨b, j⟩ := q
  have hC₁ := le_frameConst.1
  have hC₂ := le_frameConst.2
  have hs := n.frameConst_le_slack
  have hg := n.le_gap
  rcases n with e | a | a | a | a | a
  · rcases e with i | ⟨p, q⟩ | a | ⟨v, r, a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | a
    · have h' : some (b, j) = none := h
      exact absurd h' (by simp)
    · have h' : some (b, j) = none := h
      exact absurd h' (by simp)
    · have h' : some (b, j) = some (false, t) := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      refine ⟨_, rfl, ?_, ?_⟩
      · have hl := length_unit z
        refine (Nat.add_le_add_right (le_of_eq hl) _).trans ?_
        change 0 + 64 * j ≤ _ + 64 * j
        omega
      · change max j j ≤ j + _
        exact (max_self j).le.trans (Nat.le_add_right j _)
    · obtain ⟨z₀, ⟨i, j'⟩, hz, hq, hl⟩ := saves_slotProc_some
        (p := sumProc encDig reqN_space) (hg := addPar_space v r) (hf := slotN_space) h
      simp only [slotN, Prod.mk.injEq] at hq
      obtain ⟨-, rfl⟩ := hq
      obtain ⟨h₁, -, h₂, -⟩ := length_sumProc_le encDig reqN_space hz
      change j ≤ t + v + 4 at h₂
      have h₃ : (encNat 2).length ≤ 2 := length_encNat_le_self 2
      refine ⟨_, rfl, ?_, ?_⟩
      · refine (Nat.add_le_add_right (hl.trans_le h₁) _).trans ?_
        change 10 * r + 2 * (encNat 2).length + 120 + 64 * j ≤
          frameConst + 10 * r + 64 * v + 64 * t
        omega
      · change max j j ≤ t + (v + 20)
        omega
    · obtain ⟨h₁, h₂⟩ := saves_prodProc_some h
      refine ⟨_, rfl, (Nat.add_le_add_right h₂ _).trans ?_, ?_⟩
      · change _ + 64 * j ≤ frameConst + 64 * t
        omega
      · change max j j ≤ t + 20
        omega
    · obtain ⟨h₁, h₂⟩ := saves_pickProc_some h
      refine ⟨_, rfl, (Nat.add_le_add_right h₂ _).trans ?_, ?_⟩
      · change _ + 64 * j ≤ frameConst + 64 * t
        omega
      · change max j j ≤ t + 20
        omega
    · obtain ⟨h₁, h₂⟩ := saves_pickProc_some h
      refine ⟨_, rfl, (Nat.add_le_add_right h₂ _).trans ?_, ?_⟩
      · change _ + 64 * j ≤ frameConst + 64 * t
        omega
      · change max j j ≤ t + 20
        omega
    · obtain ⟨z₀, q, hz, rfl, hl⟩ := saves_slotProc_some
        (p := recipProc encDig reqB_space) (hg := place_space) (hf := budget_id (.refl _)) h
      obtain ⟨h₁, h₂, -⟩ := length_recipProc_le encDig reqB_space hz
      refine ⟨_, rfl, (Nat.add_le_add_right (hl.trans_le h₁) _).trans ?_, ?_⟩
      · change 120 + 64 * max j (bif b then t - 1 else t) ≤ frameConst + 64 * t
        cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
      · change max j (max j (bif b then t - 1 else t)) ≤ t + 20
        cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
  · obtain ⟨z₀, ⟨i, j'⟩, hz, hq, hl⟩ := saves_slotProc_some
      (p := halfProc encDig req2_space) (hg := place_space) (hf := slot2_space) h
    simp only [slot2, Prod.mk.injEq] at hq
    obtain ⟨-, rfl⟩ := hq
    obtain ⟨h₁, h₂, -⟩ := length_halfProc_le encDig req2_space hz
    refine ⟨_, rfl, (Nat.add_le_add_right (hl.trans_le h₁) _).trans ?_, ?_⟩
    · cases b
      · change 200 + 64 * (k / 2 + 7 + k / 8) ≤ frameConst + 64 * max t k
        omega
      · change 200 + 64 * max j k ≤ frameConst + 64 * max t k
        omega
    · cases b
      · change max j (k / 2 + 7 + k / 8) ≤ max t k + 20
        omega
      · change max j (max j k) ≤ max t k + 20
        omega
  · obtain ⟨h₁, h₂⟩ := saves_prodProc_some h
    refine ⟨_, rfl, (Nat.add_le_add_right h₂ _).trans ?_, ?_⟩
    · cases b
      · change _ + 64 * (k / 2 + 7 + k / 8) ≤ frameConst + 64 * max t k
        omega
      · change _ + 64 * j ≤ frameConst + 64 * max t k
        omega
    · cases b
      · change max j (k / 2 + 7 + k / 8) ≤ max t k + 20
        omega
      · change max j j ≤ max t k + 20
        omega
  · obtain ⟨z₀, hz, hl⟩ := saves_coeffProc_some h
    have h₁ := length_alphaProc_le encDig some_space hz
    have h₂ : j ≤ k / 2 + 7 := place_le_of_saves_alphaProc encDig some_space hz
    refine ⟨_, rfl, (Nat.add_le_add_right (hl.trans_le h₁) _).trans ?_, ?_⟩
    · change 6 * j + 40 + 64 * j ≤ frameConst + 64 * (k / 2 + 7 + k / 8)
      omega
    · change max j j ≤ k / 2 + 7 + k / 8 + 20
      omega
  · obtain ⟨z₀, hz, hl⟩ := saves_coeffProc_some h
    have h₁ := length_betaProc_le encDig some_space hz
    have h₂ : j ≤ k / 2 + 7 := place_le_of_saves_betaProc encDig some_space hz
    refine ⟨_, rfl, (Nat.add_le_add_right (hl.trans_le h₁) _).trans ?_, ?_⟩
    · change 6 * j + 40 + 64 * j ≤ frameConst + 64 * (k / 2 + 7 + k / 8)
      omega
    · change max j j ≤ k / 2 + 7 + k / 8 + 20
      omega
  · have h' : some (b, j) = if isLate (t, k) then some (false, t) else none := h
    split_ifs at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    refine ⟨_, rfl, ?_, ?_⟩
    · have hl := length_unit z
      refine (Nat.add_le_add_right (le_of_eq hl) _).trans ?_
      change 0 + 64 * j ≤ frameConst + 64 * j
      omega
    · change max j j ≤ j + _
      exact (max_self j).le.trans (Nat.le_add_right j _)

/-- **The frame that is saved at an empty request** is short compared to the clock. -/
theorem length_saves_none_le {n : NumNode ι} {t k : ℕ} {z : n.proc.Z}
    (h : n.proc.Saves (t, k) z none) : (n.proc.enc z).length ≤ n.slack + 64 * n.clock t k := by
  have hC₁ := le_frameConst.1
  have hC₂ := le_frameConst.2
  have hprod {z : prodProc.Z} (h : prodProc.Saves (t, k) z none) :
      (prodProc.enc z).length ≤ 40 * t + 2 * Nat.card Dig + 1300 := by
    obtain ⟨z₀, q, hz, -, hl⟩ := saves_slotProc h
    exact hl.trans_le (length_mulProc_le_place encDig req2_space length_encDig hz)
  have hpick {A : DigitAutomaton 2 Dig (Cmp × ZMod 256 × ZMod 256)} {z : (pickProc A).Z}
      (h : (pickProc A).Saves (t, k) z none) : ((pickProc A).enc z).length ≤
        4 * t + 8 * Nat.card (DigitAutomaton.Store 2 Dig (Cmp × ZMod 256 × ZMod 256)) + 44 := by
    obtain ⟨z₀, q, hz, -, hl⟩ := saves_slotProc h
    exact hl.trans_le (A.length_proc_le encReq2 encDig toDig zeroDig req2_space hz)
  rcases n with e | a | a | a | a | a
  · rcases e with i | ⟨p, q⟩ | a | ⟨v, r, a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ | a
    · exact (le_of_eq (length_unit z)).trans (Nat.zero_le _)
    · exact (le_of_eq (length_unit z)).trans (Nat.zero_le _)
    · exact (le_of_eq (length_unit z)).trans (Nat.zero_le _)
    · obtain ⟨z₀, q, hz, -, hl⟩ := saves_slotProc
        (p := sumProc encDig reqN_space) (hg := addPar_space v r) (hf := slotN_space) h
      have h₁ := length_sumProc_le_width encDig reqN_space hz
      have h₃ : (encNat 2).length ≤ 2 := length_encNat_le_self 2
      refine (hl.trans_le h₁).trans ?_
      change 10 * r + 2 * (encNat 2).length + 120 ≤ frameConst + 10 * r + 64 * v + 64 * t
      omega
    · refine (hprod h).trans ?_
      change _ ≤ frameConst + 64 * t
      omega
    · refine (hpick h).trans ?_
      change _ ≤ frameConst + 64 * t
      omega
    · refine (hpick h).trans ?_
      change _ ≤ frameConst + 64 * t
      omega
    · obtain ⟨z₀, q, hz, -, hl⟩ := saves_slotProc
        (p := recipProc encDig reqB_space) (hg := place_space) (hf := budget_id (.refl _)) h
      refine (hl.trans_le (length_recipProc_le_const encDig reqB_space hz)).trans ?_
      change _ ≤ frameConst + 64 * t
      omega
  · obtain ⟨z₀, q, hz, -, hl⟩ := saves_slotProc
      (p := halfProc encDig req2_space) (hg := place_space) (hf := slot2_space) h
    refine (hl.trans_le (length_halfProc_le_const encDig req2_space hz)).trans ?_
    change _ ≤ frameConst + 64 * max t k
    omega
  · refine (hprod h).trans ?_
    change _ ≤ frameConst + 64 * max t k
    omega
  · obtain ⟨z₀, q, hz, -, hl⟩ := saves_slotProc
      (p := alphaProc encDig some_space) (hg := swap_space) (hf := slotU_space) h
    refine (hl.trans_le (length_alphaProc_le_place encDig some_space hz)).trans ?_
    change 6 * (k / 2 + 7) + 40 ≤ frameConst + 64 * (k / 2 + 7 + k / 8)
    omega
  · obtain ⟨z₀, q, hz, -, hl⟩ := saves_slotProc
      (p := betaProc encDig some_space) (hg := swap_space) (hf := slotU_space) h
    refine (hl.trans_le (length_betaProc_le_place encDig some_space hz)).trans ?_
    change 6 * (k / 2 + 7) + 40 ≤ frameConst + 64 * (k / 2 + 7 + k / 8)
    omega
  · exact (le_of_eq (length_unit z)).trans (Nat.zero_le _)

end NumNode

/-- All saved frames of the expression's nodes are paid by the decrease of the clock, up to a
constant. The requested place and the child clock are at most the caller's clock plus a constant. -/
theorem NumExpr.exists_saves_bound {ι : Type} (e : NumExpr ι) : ∃ a g : ℕ, ∀ n ∈ e.nodes,
    ∀ (t k : ℕ) (z : n.proc.Z),
      (n.proc.Saves (t, k) z none → (n.proc.enc z).length ≤ a + 64 * n.clock t k) ∧
      ∀ q, n.proc.Saves (t, k) z (some q) → ∃ c' : NumCtx ι,
        (⟨n, t, k⟩ : NumCtx ι).step q = some c' ∧
        (n.proc.enc z).length + 64 * c'.clock ≤ a + 64 * n.clock t k ∧
        max q.2 c'.clock ≤ n.clock t k + g := by
  obtain ⟨a, ha⟩ := (e.finite_nodes.image NumNode.slack).bddAbove
  obtain ⟨g, hg⟩ := (e.finite_nodes.image NumNode.gap).bddAbove
  refine ⟨a, g, fun n hn t k z => ⟨fun h => ?_, fun q h => ?_⟩⟩
  · exact (NumNode.length_saves_none_le h).trans
      (Nat.add_le_add_right (ha (Set.mem_image_of_mem _ hn)) _)
  · obtain ⟨c', h₁, h₂, h₃⟩ := NumNode.length_saves_some_le h
    exact ⟨c', h₁, h₂.trans (Nat.add_le_add_right (ha (Set.mem_image_of_mem _ hn)) _),
      h₃.trans (Nat.add_le_add_left (hg (Set.mem_image_of_mem _ hn)) _)⟩

end Cslib.StreamArithmetic
