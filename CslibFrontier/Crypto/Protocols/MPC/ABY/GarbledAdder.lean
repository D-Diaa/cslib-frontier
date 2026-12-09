/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.ABY.OTConversions
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# ABY garbled-adder conversions (`A2Y`, `A2B`, `Y2A`) and round-trip compositions

Formalizes the garbled `k`-bit ripple-carry adder hybrid (`garbledAdderSpec`, `garbledAdderWorld`)
and the arithmetic–Yao conversions of the ABY framework [DemmlerSchneiderZohner2015] (NDSS 2015,
Sections IV-C, IV-D, and IV-F, pp. 7–8), together with round-trip compositions across all three
sharing types:

1. **Garbled `k`-bit ripple-carry adder hybrid (`GarbledAdderOp`, `garbledAdderSpec`,
   `garbledAdderAnswer`, `garbledAdderWorld`):** ideal two-party oracle evaluating `rippleAdd` on
   `k`-bit inputs with either opened bit output to `P₁` (`openSum`, used in `Y2A`) or fresh
   point-and-permute garbled output labels to `P₁` (`labelSum`, used in `A2Y`).
2. **Arithmetic-to-Yao (`a2y`, `a2yProtocol`; Section IV-C, p. 7):** evaluates the garbled `k`-bit
   adder on `(bitsEquivZMod k).symm a₀` and `(bitsEquivZMod k).symm a₁` under fresh garbler
   material `g` (`a2y_correct`, `a2yProtocol_correct`, `perfectSemiHonestPrivate_a2y`).
3. **Arithmetic-to-Boolean (`a2b`; Section IV-D, p. 7):** ABY's composition `Y2B(A2Y(a))`
   (`a2b_correct`).
4. **Garbled-adder Yao-to-Arithmetic (`y2a`, `y2aProtocol`; Section IV-F, p. 8):** `P₀` samples a
   uniform mask `r : ZMod (2 ^ k)`, opens `rippleAdd x ((bitsEquivZMod k).symm r)` to `P₁` via
   `GarbledAdderOp.openSum`, and outputs `-r`, while `P₁` converts the opened bits back to
   `ZMod (2 ^ k)` (`y2a_correct`, `y2aProtocol_correct`, `perfectSemiHonestPrivate_y2a`). Note:
   [DemmlerSchneiderZohner2015] §IV-F (p. 8) describes the prior circuit construction with a
   subtraction circuit `x - r` and shares `(r, x - r)`; here we use the algebraically equivalent
   sign-flipped form `(-r, x + r)` so both `A2Y` and `Y2A` reuse the same `rippleAdd` circuit (and
   `OTConversions.y2aViaB2A` provides ABY's preferred `B2A ∘ Y2B` conversion).
5. **Round-trip compositions:** `A → Y → B → A` (`roundtrip_A_Y_B_A` and protocol-level
   `protocol_roundtrip_A_Y_B_A`), `B → A → Y → B` (`roundtrip_B_A_Y_B`), `A → Y → A`
   (`roundtrip_A_Y_A`), and `B → Y → B` (`roundtrip_B_Y_B`).

## Scope

* `a2yProtocol` and `y2aProtocol` prove exact `PerfectSemiHonestPrivate` in the ideal
  `garbledAdderWorld` hybrid model rather than instantiating the adder via a cryptographic Yao
  garbled-circuit protocol (`CslibFrontier.Crypto.Protocols.MPC.Yao`); composing the ideal adder
  oracle with a computational Yao protocol remains out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.GarbledAdderOp`,
  `Cslib.Crypto.Protocols.MPC.ABY.garbledAdderSpec`,
  `Cslib.Crypto.Protocols.MPC.ABY.garbledAdderAnswer`,
  `Cslib.Crypto.Protocols.MPC.ABY.garbledAdderWorld`: ideal `k`-bit ripple-carry adder hybrid.
* `Cslib.Crypto.Protocols.MPC.ABY.a2y`, `Cslib.Crypto.Protocols.MPC.ABY.a2ySchedule`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2yProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2yFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.a2ySim`:
  Arithmetic-to-Yao conversion.
* `Cslib.Crypto.Protocols.MPC.ABY.a2b`: Arithmetic-to-Boolean conversion `Y2B ∘ A2Y`.
* `Cslib.Crypto.Protocols.MPC.ABY.y2a`, `Cslib.Crypto.Protocols.MPC.ABY.y2aSchedule`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.y2aSim`:
  garbled-adder Yao-to-Arithmetic conversion.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.a2y_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.a2yProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_a2y`.
* `Cslib.Crypto.Protocols.MPC.ABY.a2b_correct`.
* `Cslib.Crypto.Protocols.MPC.ABY.y2a_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2aProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2a`.
* `Cslib.Crypto.Protocols.MPC.ABY.roundtrip_A_Y_B_A`,
  `Cslib.Crypto.Protocols.MPC.ABY.roundtrip_B_A_Y_B`,
  `Cslib.Crypto.Protocols.MPC.ABY.roundtrip_A_Y_A`,
  `Cslib.Crypto.Protocols.MPC.ABY.roundtrip_B_Y_B`,
  `Cslib.Crypto.Protocols.MPC.ABY.protocol_roundtrip_A_Y_B_A`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-C, IV-D,
  and IV-F (pp. 7–8).
* [V. Kolesnikov and T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008], ICALP 2008.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Garbled `k`-Bit Ripple-Carry Adder Hybrid Oracle -/

/-- Operations of the garbled `k`-bit ripple-carry adder hybrid oracle:
* `openSum` (for `Y2A`): adds Yao-shared `x` and `P₀`'s mask bits `rBits`, opening `x + r` to `P₁`.
* `labelSum` (for `A2Y`): adds `P₀`'s `a₀Bits` and `P₁`'s `a₁Bits`, returning garbled output
  labels under `gOut` to `P₁`. -/
inductive GarbledAdderOp : Type where
  /-- Garbled ripple-carry addition with opened bit-vector output to `P₁` (used in `Y2A`). -/
  | openSum
  /-- Garbled ripple-carry addition with garbled output wire labels to `P₁` (used in `A2Y`). -/
  | labelSum
  deriving DecidableEq

/-- Ideal two-party oracle specification for the garbled `k`-bit ripple-carry adder hybrid. -/
@[expose, reducible] def garbledAdderSpec (k : ℕ) (L : Type) : MultiOracleSpec where
  Op := GarbledAdderOp
  arity _ := 2
  Query
    | .openSum => Fin.cases (YGarblerShare k L × BitString k) (fun _ => Fin k → L × Bool)
    | .labelSum => Fin.cases (BitString k × YGarblerShare k L) (fun _ => BitString k)
  Answer
    | .openSum => Fin.cases Unit (fun _ => BitString k)
    | .labelSum => Fin.cases Unit (fun _ => Fin k → L × Bool)

/-- Answer tuple of `garbledAdderSpec k L`, evaluating the explicit `k`-bit ripple-carry adder
`rippleAdd`. -/
@[expose] def garbledAdderAnswer {k : ℕ} {L : Type} (op : GarbledAdderOp)
    (q : (s : Fin 2) → (garbledAdderSpec k L).Query op s) (s : Fin 2) :
    (garbledAdderSpec k L).Answer op s :=
  match op with
  | .openSum =>
    Fin.cases () (fun _ => rippleAdd (YShare.secret ⟨(q 0).1, q 1⟩) (q 0).2) s
  | .labelSum =>
    Fin.cases () (fun _ j => (q 0).2.label j (rippleAdd (q 0).1 (q 1) j)) s

/-- Ideal memoryless world for the garbled `k`-bit ripple-carry adder hybrid. -/
def garbledAdderWorld (k : ℕ) (L : Type) : MultiOracleWorld (garbledAdderSpec k L) :=
  fun op q => pure (garbledAdderAnswer op q)

/-! ### Section 1: Arithmetic-to-Yao (`A2Y`, §IV-C) and Arithmetic-to-Boolean (`A2B`, §IV-D) -/

/-- ABY `A2Y` conversion ([DemmlerSchneiderZohner2015], Section IV-C, p. 7): given arithmetic
shares `a` and fresh garbler wire material `g`, evaluates `rippleAdd` on the bit decompositions of
`a.share0` and `a.share1` to produce a valid `YShare k L` of `a.secret`. -/
@[expose] def a2y {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) : YShare k L where
  garbler := g
  active j :=
    g.label j (rippleAdd ((bitsEquivZMod k).symm a.share0) ((bitsEquivZMod k).symm a.share1) j)

/-- **ABY `A2Y` Correctness**: `a2y a g` is a valid `YShare k L` encoding the `k`-bit
decomposition `(bitsEquivZMod k).symm a.secret`. -/
theorem a2y_correct {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) :
    (a2y a g).Valid ((bitsEquivZMod k).symm a.secret) := fun j => by
  simp only [a2y, AShare.secret, rippleAdd_bitsEquivZMod_symm]

/-- ABY `A2B` conversion ([DemmlerSchneiderZohner2015], Section IV-D, p. 7): `Y2B(A2Y(a))`. -/
@[expose] def a2b {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) : BShare k :=
  y2b (a2y a g)

/-- **ABY `A2B` Correctness**: `(a2b a g).secret = (bitsEquivZMod k).symm a.secret`. -/
theorem a2b_correct {k : ℕ} {L : Type} (a : AShare k) (g : YGarblerShare k L) :
    (a2b a g).secret = (bitsEquivZMod k).symm a.secret :=
  y2b_correct (a2y_correct a g)

/-- Schedule of `a2yProtocol`: one call to `GarbledAdderOp.labelSum`. -/
@[expose, reducible] def a2ySchedule (k : ℕ) (L : Type) :
    Schedule 2 (garbledAdderSpec k L) :=
  [.oracle .labelSum (Function.Embedding.refl (Fin 2))]

private def a2yQuery (k : ℕ) (L : Type)
    (s : Fin ((garbledAdderSpec k L).arity .labelSum))
    (st : ZMod (2 ^ k) ×
      TwoPartyCoins (YGarblerShare k L) (Function.Embedding.refl (Fin 2) s)) :
    (garbledAdderSpec k L).Query .labelSum s :=
  Fin.cases
    (fun (st : ZMod (2 ^ k) × YGarblerShare k L) => ((bitsEquivZMod k).symm st.1, st.2))
    (fun _ (st : ZMod (2 ^ k) × Unit) => (bitsEquivZMod k).symm st.1) s st

private def a2yOutput (k : ℕ) (L : Type) (i : Fin 2)
    (st : (ZMod (2 ^ k) × TwoPartyCoins (YGarblerShare k L) i) ×
      (Round.oracle (spec := garbledAdderSpec k L) .labelSum
        (Function.Embedding.refl (Fin 2))).Received i) : YaoPartyType k L i :=
  Fin.cases
    (fun (((_, g), _) : (ZMod (2 ^ k) × YGarblerShare k L) × _) => g)
    (fun j st => st.2 j.succ rfl) i st

/-- Interactive two-party ABY `A2Y` protocol in the `garbledAdderSpec k L`-hybrid model. -/
noncomputable def a2yProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Protocol 2 (garbledAdderSpec k L) (a2ySchedule k L)
      (fun _ => ZMod (2 ^ k)) (TwoPartyCoins (YGarblerShare k L)) (YaoPartyType k L) where
  sampleCoins := sampleTwoPartyCoins (YGarblerShare k L)
  steps := .oracle (a2yQuery k L) (.done (a2yOutput k L))

/-- Ideal randomized two-party `A2Y` functionality: samples a fresh uniform `YGarblerShare k L`
and delivers `(g, fun j => g.label j ((bitsEquivZMod k).symm (x 0 + x 1) j))`. -/
noncomputable def a2yFunctionality (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Functionality 2 (fun _ => ZMod (2 ^ k)) (YaoPartyType k L) := fun x => do
  let g ← ProbComp.uniform (YGarblerShare k L)
  return Fin.cases g (fun _ j => g.label j ((bitsEquivZMod k).symm (x 0 + x 1) j))

private def a2yViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : ZMod (2 ^ k)) (yi : YaoPartyType k L i) :
    PartyView (fun _ => ZMod (2 ^ k)) (TwoPartyCoins (YGarblerShare k L))
      (a2ySchedule k L) i :=
  Fin.cases
    (fun (g : YGarblerShare k L) =>
      { input := xi
        coins := g
        received := (fun s _ => Fin.cases () (fun _ => fun j => g.label j false) s, ()) })
    (fun _ (act : Fin k → L × Bool) =>
      { input := xi
        coins := ()
        received := (fun s _ => Fin.cases () (fun _ => act) s, ()) }) i yi

/-- Static coalition simulator for `a2yProtocol`: each corrupted party deterministically
reconstructs its view from its own input and output. -/
def a2ySim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (a2ySchedule k L)
      (fun _ => ZMod (2 ^ k)) (TwoPartyCoins (YGarblerShare k L)) (YaoPartyType k L) I :=
  fun xI yI => pure fun i => a2yViewOfInOut k L i.val (xI i) (yI i)

private theorem evalWith_a2yProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → ZMod (2 ^ k)) :
    (a2yProtocol k L).evalWith (garbledAdderWorld k L) x =
      (ProbComp.eval (a2yFunctionality k L x)).map fun y =>
        (fun i => a2yViewOfInOut k L i (x i) (y i), y) := by
  refine evalWith_singleOracleYao (garbledAdderWorld k L) (a2yProtocol k L) (a2yQuery k L)
    (a2yOutput k L) rfl rfl (garbledAdderAnswer .labelSum) (fun _ => rfl)
    (fun x => (bitsEquivZMod k).symm (x 0 + x 1)) (a2yViewOfInOut k L) x
    (fun g i => ?_) (fun g i => ?_)
  · match i with
    | 0 =>
      exact partyView_singleOracle_ext rfl rfl fun s hs => match s with
        | 0 => rfl | 1 => by simp at hs
    | 1 =>
      exact partyView_singleOracle_ext rfl rfl fun s hs => match s with
        | 0 => by simp at hs
        | 1 => funext fun j =>
          congrArg (g.label j) (congrFun (rippleAdd_bitsEquivZMod_symm (x 0) (x 1)) j)
  · match i with
    | 0 => rfl
    | 1 =>
      exact funext fun j =>
        congrArg (g.label j) (congrFun (rippleAdd_bitsEquivZMod_symm (x 0) (x 1)) j)

/-- Every execution of `a2yProtocol` in `garbledAdderWorld` outputs a valid `YShare k L` encoding
`(bitsEquivZMod k).symm (x 0 + x 1)`. -/
theorem a2yProtocol_correct (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → ZMod (2 ^ k))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ k))
      (TwoPartyCoins (YGarblerShare k L)) (a2ySchedule k L) i) ×
      ((i : Fin 2) → YaoPartyType k L i)}
    (hres : res ∈ ((a2yProtocol k L).evalWith (garbledAdderWorld k L) x).support) :
    YShare.Valid ⟨res.2 0, res.2 1⟩ ((bitsEquivZMod k).symm (x 0 + x 1)) := by
  rw [evalWith_a2yProtocol, a2yFunctionality] at hres
  supp_cases hres [ProbComp.eval_uniform] with ⟨_, ⟨g, -, rfl⟩, rfl⟩
  exact fun _ => rfl

/-- **Perfect Semi-Honest Privacy of ABY `A2Y`** in `garbledAdderWorld k L`:
`a2yProtocol k L` realizes `a2yFunctionality k L` with exact distribution equality against every
static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_a2y (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    PerfectSemiHonestPrivate (a2yProtocol k L) (garbledAdderWorld k L)
      (a2yFunctionality k L) (a2ySim k L) := fun I x => by
  simp only [idealJoint, a2ySim, map_pure, bind_pure_comp, ProbComp.eval_map,
    Protocol.realJoint, evalWith_a2yProtocol, PMF.map_comp]
  rfl

/-! ### Section 2: Garbled-Adder Yao-to-Arithmetic (`Y2A`, Section IV-F) -/

/-- Garbled-adder ABY `Y2A` conversion (sign-flipped additive-masking variant of
[DemmlerSchneiderZohner2015], Section IV-F, p. 8): `P₀` masks `x` with `r : ZMod (2 ^ k)` via
`rippleAdd`, outputs `-r`, and `P₁` outputs
`bitsEquivZMod k (rippleAdd x ((bitsEquivZMod k).symm r))`. -/
@[expose] def y2a {k : ℕ} {L : Type} (y : YShare k L) (r : ZMod (2 ^ k)) : AShare k where
  share0 := -r
  share1 := bitsEquivZMod k (rippleAdd y.secret ((bitsEquivZMod k).symm r))

/-- **ABY `Y2A` Correctness**: on any valid `YShare k L` encoding `x` and any mask
`r : ZMod (2 ^ k)`, `(y2a y r).secret = bitsEquivZMod k x`. -/
theorem y2a_correct {k : ℕ} {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) (r : ZMod (2 ^ k)) :
    (y2a y r).secret = bitsEquivZMod k x := by
  rw [AShare.secret, y2a, y.secret_of_valid hv, bitsEquivZMod_rippleAdd, Equiv.apply_symm_apply]
  ring

/-- Schedule of `y2aProtocol`: one call to `GarbledAdderOp.openSum`. -/
@[expose, reducible] def y2aSchedule (k : ℕ) (L : Type) :
    Schedule 2 (garbledAdderSpec k L) :=
  [.oracle .openSum (Function.Embedding.refl (Fin 2))]

private def y2aQuery (k : ℕ) (L : Type)
    (s : Fin ((garbledAdderSpec k L).arity .openSum))
    (st : YaoPartyType k L (Function.Embedding.refl (Fin 2) s) ×
      TwoPartyCoins (ZMod (2 ^ k)) (Function.Embedding.refl (Fin 2) s)) :
    (garbledAdderSpec k L).Query .openSum s :=
  Fin.cases
    (fun (st : YGarblerShare k L × ZMod (2 ^ k)) => (st.1, (bitsEquivZMod k).symm st.2))
    (fun _ (st : (Fin k → L × Bool) × Unit) => st.1) s st

private def y2aOutput (k : ℕ) (L : Type) (i : Fin 2)
    (st : (YaoPartyType k L i × TwoPartyCoins (ZMod (2 ^ k)) i) ×
      (Round.oracle (spec := garbledAdderSpec k L) .openSum
        (Function.Embedding.refl (Fin 2))).Received i) : ZMod (2 ^ k) :=
  Fin.cases
    (fun (((_, r), _) : (YGarblerShare k L × ZMod (2 ^ k)) × _) => -r)
    (fun j st => bitsEquivZMod k (st.2 j.succ rfl)) i st

/-- Interactive two-party garbled-adder `Y2A` protocol in the `garbledAdderSpec k L`-hybrid model.
-/
noncomputable def y2aProtocol (k : ℕ) (L : Type) :
    Protocol 2 (garbledAdderSpec k L) (y2aSchedule k L)
      (YaoPartyType k L) (TwoPartyCoins (ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) where
  sampleCoins := sampleTwoPartyCoins (ZMod (2 ^ k))
  steps := .oracle (y2aQuery k L) (.done (y2aOutput k L))

/-- Ideal randomized two-party `Y2A` functionality: outputs uniform additive shares summing to
`bitsEquivZMod k (YShare.secret ⟨x 0, x 1⟩)`. -/
noncomputable def y2aFunctionality (k : ℕ) (L : Type) :
    Functionality 2 (YaoPartyType k L) (fun _ => ZMod (2 ^ k)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (bitsEquivZMod k (YShare.secret ⟨x 0, x 1⟩))

private def y2aViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : YaoPartyType k L i) (yi : ZMod (2 ^ k)) :
    PartyView (YaoPartyType k L) (TwoPartyCoins (ZMod (2 ^ k))) (y2aSchedule k L) i :=
  Fin.cases
    (fun (g : YGarblerShare k L) =>
      { input := g
        coins := -yi
        received := (fun s _ => Fin.cases () (fun _ => fun _ => false) s, ()) })
    (fun _ (act : Fin k → L × Bool) =>
      { input := act
        coins := ()
        received := (fun s _ => Fin.cases () (fun _ => (bitsEquivZMod k).symm yi) s, ()) }) i xi

/-- Static coalition simulator for `y2aProtocol`: `P₀`'s coin is `-y₀` and `P₁`'s opened adder
output is `(bitsEquivZMod k).symm y₁`. -/
def y2aSim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (y2aSchedule k L)
      (YaoPartyType k L) (TwoPartyCoins (ZMod (2 ^ k))) (fun _ => ZMod (2 ^ k)) I :=
  fun xI yI => pure fun i => y2aViewOfInOut k L i.val (xI i) (yI i)

private theorem evalWith_y2aProtocol (k : ℕ) (L : Type) (x : (i : Fin 2) → YaoPartyType k L i) :
    (y2aProtocol k L).evalWith (garbledAdderWorld k L) x =
      (ProbComp.eval (y2aFunctionality k L x)).map fun y =>
        (fun i => y2aViewOfInOut k L i (x i) (y i), y) := by
  set target : ZMod (2 ^ k) := bitsEquivZMod k (YShare.secret ⟨x 0, x 1⟩)
  rw [Protocol.evalWith_eq, y2aProtocol, eval_pi_sampleTwoPartyCoins, y2aFunctionality,
    ProbComp.eval_sampleAdditiveShares_two]
  simp only [pmf_norm, Protocol.outputOfView, garbledAdderWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, Steps.outputAt]
  relabel_uniform (Equiv.neg (ZMod (2 ^ k))) with r
  have hadd : bitsEquivZMod k (rippleAdd (YShare.secret ⟨x 0, x 1⟩) ((bitsEquivZMod k).symm r)) =
      target + r := by
    rw [bitsEquivZMod_rippleAdd, Equiv.apply_symm_apply]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · match i with
    | 0 =>
      refine PartyView.ext rfl (neg_neg r).symm (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => rfl
      | 1 => simp at hs
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => simp at hs
      | 1 =>
        change rippleAdd (YShare.secret ⟨x 0, x 1⟩) ((bitsEquivZMod k).symm r) =
          (bitsEquivZMod k).symm (target - -r)
        rw [sub_neg_eq_add, ← hadd, Equiv.symm_apply_apply]
  · match i with
    | 0 => rfl
    | 1 =>
      change bitsEquivZMod k (rippleAdd (YShare.secret ⟨x 0, x 1⟩) ((bitsEquivZMod k).symm r)) =
        target - -r
      rw [sub_neg_eq_add, hadd]

/-- Every execution of `y2aProtocol` on a valid `YShare k L` encoding `x` outputs arithmetic shares
summing to `bitsEquivZMod k x`. -/
theorem y2aProtocol_correct (k : ℕ) (L : Type) (y : YShare k L) (x : BitString k)
    (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (YaoPartyType k L)
      (TwoPartyCoins (ZMod (2 ^ k))) (y2aSchedule k L) i) ×
      (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((y2aProtocol k L).evalWith (garbledAdderWorld k L)
      (Fin.cases y.garbler (fun _ => y.active))).support) :
    res.2 0 + res.2 1 = bitsEquivZMod k x := by
  rw [evalWith_y2aProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨out, hout, rfl⟩ := hres
  have hsum := ProbComp.sum_sampleAdditiveShares _ hout
  rw [Fin.sum_univ_two] at hsum
  change out 0 + out 1 = bitsEquivZMod k y.secret at hsum
  rw [y.secret_of_valid hv] at hsum
  exact hsum

/-- **Perfect Semi-Honest Privacy of ABY `Y2A`** in `garbledAdderWorld k L`:
`y2aProtocol k L` realizes `y2aFunctionality k L` with exact distribution equality against every
static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_y2a (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivate (y2aProtocol k L) (garbledAdderWorld k L)
      (y2aFunctionality k L) (y2aSim k L) := fun I x => by
  simp only [idealJoint, y2aSim, map_pure, bind_pure_comp, ProbComp.eval_map,
    Protocol.realJoint, evalWith_y2aProtocol, PMF.map_comp]
  rfl

/-! ### Section 3: Round-Trip Conversions (`A → Y → B → A`, `B → A → Y → B`, `A ↔ Y`, `B ↔ Y`) -/

/-- **Round-Trip `A → Y → B → A`**: converting an arithmetic share `a : AShare k` via `a2y`,
zero-communication `y2b`, and OT-based `b2a` recovers the exact secret `a.secret`. -/
theorem roundtrip_A_Y_B_A {k : ℕ} {L : Type} (a : AShare k)
    (g : YGarblerShare k L) (r : Fin k → ZMod (2 ^ k)) :
    (b2a k (y2b (a2y a g)) r).secret = a.secret := by
  rw [b2a_correct, y2b_correct (a2y_correct a g), Equiv.apply_symm_apply]

/-- **Round-Trip `B → A → Y → B`**: converting a Boolean share `b : BShare k` via OT-based `b2a`,
garbled-adder `a2y`, and zero-communication `y2b` recovers the exact bit vector `b.secret`. -/
theorem roundtrip_B_A_Y_B {k : ℕ} {L : Type} (b : BShare k)
    (r : Fin k → ZMod (2 ^ k)) (g : YGarblerShare k L) :
    (y2b (a2y (b2a k b r) g)).secret = b.secret := by
  rw [y2b_correct (a2y_correct _ g), b2a_correct, Equiv.symm_apply_apply]

/-- **Round-Trip `A → Y → A`**: composing `a2y` and `y2a` recovers `a.secret`. -/
theorem roundtrip_A_Y_A {k : ℕ} {L : Type} (a : AShare k)
    (g : YGarblerShare k L) (r : ZMod (2 ^ k)) :
    (y2a (a2y a g) r).secret = a.secret := by
  rw [y2a_correct (a2y_correct a g), Equiv.apply_symm_apply]

/-- **Round-Trip `B → Y → B`**: composing `b2y` and `y2b` recovers `b.secret`. -/
theorem roundtrip_B_Y_B {k : ℕ} {L : Type} (b : BShare k) (g : YGarblerShare k L) :
    (y2b (b2y b g)).secret = b.secret :=
  y2b_correct (b2y_correct b g)

/-- Protocol-level `A → Y → B → A` round-trip: chaining supported executions of `a2yProtocol`,
`y2bProtocol`, and `b2aProtocol` recovers the exact arithmetic secret `a 0 + a 1`. -/
theorem protocol_roundtrip_A_Y_B_A {k : ℕ} {L : Type} [Fintype L] [Nonempty L]
    (a : Fin 2 → ZMod (2 ^ k))
    {r₁ : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ k))
      (TwoPartyCoins (YGarblerShare k L)) (a2ySchedule k L) i) ×
      ((i : Fin 2) → YaoPartyType k L i)}
    (hr₁ : r₁ ∈ ((a2yProtocol k L).evalWith (garbledAdderWorld k L) a).support)
    {r₂ : ((i : Fin 2) → PartyView (YaoPartyType k L) (fun _ => Unit)
      ([] : Schedule 2 noOracleSpec) i) × (Fin 2 → BitString k)}
    (hr₂ : r₂ ∈ ((y2bProtocol k L).evalWith noOracleWorld
      (Fin.cases (r₁.2 0) (fun _ => r₁.2 1))).support)
    {r₃ : ((i : Fin 2) → PartyView (fun _ => BitString k)
      (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) i) ×
      (Fin 2 → ZMod (2 ^ k))}
    (hr₃ : r₃ ∈ ((b2aProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) r₂.2).support) :
    r₃.2 0 + r₃.2 1 = a 0 + a 1 := by
  have hy : YShare.Valid ⟨r₁.2 0, r₁.2 1⟩ ((bitsEquivZMod k).symm (a 0 + a 1)) :=
    a2yProtocol_correct k L a hr₁
  have hb : r₂.2 0 + r₂.2 1 = (bitsEquivZMod k).symm (a 0 + a 1) :=
    y2bProtocol_correct k L ⟨r₁.2 0, r₁.2 1⟩ ((bitsEquivZMod k).symm (a 0 + a 1)) hy hr₂
  rw [b2aProtocol_correct k r₂.2 hr₃, hb, Equiv.apply_symm_apply]

end Cslib.Crypto.Protocols.MPC.ABY
