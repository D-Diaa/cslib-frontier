/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Protocols.MPC.ABY.Basic
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# ABY zero-communication and OT-based share conversions (`Y2B`, `B2Y`, `B2A`, `Y2A`)

Formalizes the three non-garbled-circuit conversions of the ABY framework
[DemmlerSchneiderZohner2015] (NDSS 2015, Section IV, pp. 7–8), together with ABY's preferred
`Y2A = B2A ∘ Y2B` composition:

1. **Yao-to-Boolean (`y2b`, `y2bProtocol`; Section IV-A, p. 7):** zero-communication colour-bit
   extraction in `noOracleWorld`, setting `P₀`'s Boolean share to its permutation bits `perm` and
   `P₁`'s Boolean share to the colour bits of its active labels (`y2b_correct`,
   `y2b_decodeWord_eq` bridging to `Cslib.Crypto.Garbling.PointPermute.decodeWord`,
   `y2bProtocol_correct`, `perfectSemiHonestPrivate_y2b`, `y2b_share_uniform`).
2. **Boolean-to-Yao (`b2y`, `b2yProtocol`; Section IV-B, p. 7):** one batched `k`-OT call in
   `batchOTWorld k (L × Bool)`. `P₀` samples fresh wire material `g : YGarblerShare k L` and
   offers `(g.label j (b₀ j), g.label j (!b₀ j))`; `P₁` chooses with `b₁ j` (`b2y_correct`,
   `b2yProtocol_correct`, `perfectSemiHonestPrivate_b2y`).
3. **Boolean-to-Arithmetic (`b2aBit`, `b2a`, `b2aProtocol`; Section IV-E, p. 7):** one batched
   `k`-OT call in `batchOTWorld k (ZMod (2 ^ k))`. `P₀` draws uniform masks `r : Fin k → ZMod (2^k)`
   and offers `(if b₀ j then 2^j else 0) - r j` for choice `false` and
   `(if b₀ j then 0 else 2^j) - r j` for choice `true`; `P₁` chooses with `b₁ j` and both sum
   their `k` values (`b2aBit_correct`, `b2a_correct`, `b2aProtocol_correct`,
   `perfectSemiHonestPrivate_b2a` for every `k : ℕ`). Note: in [DemmlerSchneiderZohner2015] §IV-E
   (p. 7), the prose swaps the expressions of `s_{i,0}` and `s_{i,1}`, while the receiver formula
   immediately following it requires `s_{i,c} = (b₀[i] ⊕ c) · 2^i - r_i`, which `b2aBitOffer`
   implements.
4. **ABY's composed Yao-to-Arithmetic (`y2aViaB2A`; Section IV-F, p. 8):** `B2A(Y2B(y))`,
   avoiding a garbled subtraction circuit (`y2aViaB2A_correct`).

## Scope

* All privacy theorems prove exact joint view-and-output `PerfectSemiHonestPrivate` against every
  static coalition `I : Finset (Fin 2)` in the ideal `noOracleWorld` or `batchOTWorld` hybrid
  model with unrestricted `ProbComp` simulators; OT extension, C-OT communication truncation
  (§IV-E), and computational PPT simulator certificates are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY.y2b`, `Cslib.Crypto.Protocols.MPC.ABY.y2bProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2bFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.y2bSim`:
  zero-communication Yao-to-Boolean conversion.
* `Cslib.Crypto.Protocols.MPC.ABY.b2yBitOffer`, `Cslib.Crypto.Protocols.MPC.ABY.b2y`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2ySchedule`, `Cslib.Crypto.Protocols.MPC.ABY.b2yProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2yFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.b2ySim`:
  OT-based Boolean-to-Yao conversion.
* `Cslib.Crypto.Protocols.MPC.ABY.b2aBitOffer`, `Cslib.Crypto.Protocols.MPC.ABY.b2aBit`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2a`, `Cslib.Crypto.Protocols.MPC.ABY.b2aSchedule`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aProtocol`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aFunctionality`, `Cslib.Crypto.Protocols.MPC.ABY.b2aSim`:
  OT-based Boolean-to-Arithmetic conversion.
* `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A`: composed `B2A ∘ Y2B` conversion.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY.y2b_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2b_decodeWord_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2bProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_y2b`,
  `Cslib.Crypto.Protocols.MPC.ABY.y2b_share_uniform`.
* `Cslib.Crypto.Protocols.MPC.ABY.b2y_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2yProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2y`.
* `Cslib.Crypto.Protocols.MPC.ABY.b2aBit_correct`, `Cslib.Crypto.Protocols.MPC.ABY.b2a_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.b2aProtocol_correct`,
  `Cslib.Crypto.Protocols.MPC.ABY.perfectSemiHonestPrivate_b2a`.
* `Cslib.Crypto.Protocols.MPC.ABY.y2aViaB2A_correct`.

## References

* [D. Demmler, T. Schneider, and M. Zohner, *ABY – A Framework for Efficient Mixed-Protocol
  Secure Two-Party Computation*][DemmlerSchneiderZohner2015], NDSS 2015, Sections IV-A, IV-B,
  IV-E, and IV-F (pp. 7–8).
* [D. Beaver, S. Micali, and P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990], STOC 1990.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.3.2 (Eq. 7.20, p. 640).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY

open Cslib Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Section 1: Yao-to-Boolean (`Y2B`, Section IV-A) -/

/-- Zero-communication ABY `Y2B` conversion ([DemmlerSchneiderZohner2015], Section IV-A, p. 7):
`P₀` outputs its permutation bits `y.garbler.perm` and `P₁` outputs its active colour bits
`fun j => (y.active j).2`. -/
@[expose] def y2b {k : ℕ} {L : Type} (y : YShare k L) : BShare k where
  share0 := y.garbler.perm
  share1 := fun j => (y.active j).2

/-- **ABY `Y2B` Correctness**: on any valid `YShare k L` encoding `x`, the extracted Boolean
shares XOR to `x`. -/
theorem y2b_correct {k : ℕ} {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) : (y2b y).secret = x := by
  ext j
  have h := congrFun (y.secret_of_valid hv) j
  simpa [BShare.secret, y2b, YShare.secret, Garbling.decode, add_comm] using h

/-- Point-and-permute garbling compatibility: on word-encoded `(κ + 2)`-bit labels
(`BitString (κ + 1) × Bool`), `PointPermute.decodeWord` decodes `y2b`'s active labels under `P₀`'s
permutation bits to the exact Boolean secret `(y2b y).secret`. -/
theorem y2b_decodeWord_eq {k κ : ℕ} (y : YShare k (BitString (κ + 1))) :
    PointPermute.decodeWord (List.ofFn y.garbler.perm)
        (List.ofFn fun j => labelBits (y.active j)).flatten =
      some (List.ofFn (y2b y).secret) := by
  rw [PointPermute.decodeWord_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun j => ?_)
  simp [Garbling.decode, BShare.secret, y2b, add_comm]

private def y2bDetOut (k : ℕ) (L : Type) (x : (i : Fin 2) → YaoPartyType k L i)
    (i : Fin 2) : BitString k :=
  Fin.cases (fun (g : YGarblerShare k L) => g.perm)
    (fun _ (act : Fin k → L × Bool) j => (act j).2) i (x i)

/-- Zero-communication ABY `Y2B` protocol (`noOracleSpec`, empty schedule `[]`). -/
def y2bProtocol (k : ℕ) (L : Type) :
    Protocol 2 noOracleSpec [] (YaoPartyType k L) (fun _ => Unit) (fun _ => BitString k) where
  sampleCoins _ := pure ()
  steps := .done fun i st =>
    Fin.cases (fun (g : YGarblerShare k L) => g.perm)
      (fun _ (act : Fin k → L × Bool) j => (act j).2) i st.1

/-- Deterministic ideal functionality of `y2bProtocol`. -/
def y2bFunctionality (k : ℕ) (L : Type) :
    Functionality 2 (YaoPartyType k L) (fun _ => BitString k) :=
  .ofDeterministic (y2bDetOut k L)

/-- Coalition simulator for `y2bProtocol` (zero coins, empty transcript). -/
def y2bSim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (spec := noOracleSpec) ([] : Schedule 2 noOracleSpec)
      (YaoPartyType k L) (fun _ => Unit) (fun _ => BitString k) I :=
  fun xI _ => pure fun i => ⟨xI i, (), ()⟩

/-- Every execution of `y2bProtocol` on a valid `YShare k L` outputs Boolean shares XORing to `x`.
-/
theorem y2bProtocol_correct (k : ℕ) (L : Type) (y : YShare k L) (x : BitString k)
    (hv : y.Valid x)
    {res : ((i : Fin 2) → PartyView (YaoPartyType k L) (fun _ => Unit)
      ([] : Schedule 2 noOracleSpec) i) × (Fin 2 → BitString k)}
    (hres : res ∈ ((y2bProtocol k L).evalWith noOracleWorld
      (Fin.cases y.garbler (fun _ => y.active))).support) :
    res.2 0 + res.2 1 = x := by
  rw [Protocol.evalWith_eq] at hres
  supp_cases hres [y2bProtocol, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt] with
    ⟨r, -, -, rfl⟩
  exact y2b_correct hv

/-- **Perfect Semi-Honest Privacy of ABY `Y2B`** (zero communication, `noOracleWorld`):
`y2bProtocol k L` realizes `y2bFunctionality k L` with exact distribution equality against every
static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_y2b (k : ℕ) (L : Type) :
    PerfectSemiHonestPrivate (y2bProtocol k L) noOracleWorld
      (y2bFunctionality k L) (y2bSim k L) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    have hpi : ProbComp.eval (OracleComp.pi fun _ : Fin 2 => (pure () : ProbComp Unit)) =
        PMF.pure (fun _ => ()) := by
      ext r
      rw [ProbComp.eval_pi, PMF.pi_apply, PMF.pure_apply, Fin.prod_univ_two]
      have hr : r = fun _ => () := funext fun _ => rfl
      simp [hr]
    rw [Protocol.evalWith_eq]
    simp only [y2bSim, y2bProtocol, Steps.evalWith_done, hpi, pmf_norm]
    rfl
  · intro x res hres
    rw [Protocol.evalWith_eq] at hres
    supp_cases hres [y2bProtocol, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt] with
      ⟨r, -, -, rfl⟩
    ext i j
    fin_cases i <;> rfl

/-- Over uniform point-and-permute bits `perm`, `y2b` yields symmetrically distributed uniform
Boolean shares of `x`. -/
theorem y2b_share_uniform {k : ℕ} (x : BitString k) :
    (PMF.uniformOfFintype (BitString k)).map (fun p => BShare.mk p (p + x)) =
      (PMF.uniformOfFintype (BitString k)).map (fun c => BShare.mk (c + x) c) := by
  relabel_uniform ← (Equiv.addRight x) with c
  simp [BitString.add_cancel_right]

/-! ### Section 2: Boolean-to-Yao (`B2Y`, Section IV-B) -/

/-- `P₀`'s 1-out-of-2 OT offer pair for wire `j` in ABY `B2Y` ([DemmlerSchneiderZohner2015],
Section IV-B, p. 7): for choice `false`, `g.label j b₀`; for choice `true`, `g.label j (!b₀)`. -/
@[expose] def b2yBitOffer {k : ℕ} {L : Type}
    (g : YGarblerShare k L) (j : Fin k) (b₀ : Bool) : Bool → L × Bool
  | false => g.label j b₀
  | true => g.label j (!b₀)

@[simp] theorem b2yBitOffer_apply {k : ℕ} {L : Type}
    (g : YGarblerShare k L) (j : Fin k) (b₀ c : Bool) :
    b2yBitOffer g j b₀ c = g.label j (b₀ + c) := by
  cases b₀ <;> cases c <;> rfl

/-- ABY `B2Y` conversion ([DemmlerSchneiderZohner2015], Section IV-B, p. 7): given Boolean shares
`b` and fresh garbler wire material `g`, `P₀` keeps `g` and `P₁` receives active wire labels
`fun j => b2yBitOffer g j (b.share0 j) (b.share1 j)` via `k` parallel 1-out-of-2 OTs. -/
@[expose] def b2y {k : ℕ} {L : Type} (b : BShare k) (g : YGarblerShare k L) : YShare k L where
  garbler := g
  active j := b2yBitOffer g j (b.share0 j) (b.share1 j)

/-- **ABY `B2Y` Correctness**: `b2y b g` is a valid `YShare k L` encoding `b.secret`. -/
theorem b2y_correct {k : ℕ} {L : Type} (b : BShare k) (g : YGarblerShare k L) :
    (b2y b g).Valid b.secret := fun j => by
  simp only [b2y, b2yBitOffer_apply, BShare.secret, Pi.add_apply]

/-- Schedule of `b2yProtocol`: one batched `k`-OT call over wire labels `L × Bool`. -/
@[expose, reducible] def b2ySchedule (k : ℕ) (L : Type) :
    Schedule 2 (batchOTSpec k (L × Bool)) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

private def b2yQuery (k : ℕ) (L : Type) (s : Fin ((batchOTSpec k (L × Bool)).arity ()))
    (st : BitString k × TwoPartyCoins (YGarblerShare k L) (Function.Embedding.refl (Fin 2) s)) :
    (batchOTSpec k (L × Bool)).Query () s :=
  Fin.cases
    (fun (st : BitString k × YGarblerShare k L) j c => b2yBitOffer st.2 j (st.1 j) c)
    (fun _ st => st.1) s st

private def b2yOutput (k : ℕ) (L : Type) (i : Fin 2)
    (st : (BitString k × TwoPartyCoins (YGarblerShare k L) i) ×
      (Round.oracle (spec := batchOTSpec k (L × Bool)) ()
        (Function.Embedding.refl (Fin 2))).Received i) : YaoPartyType k L i :=
  Fin.cases
    (fun (((_, g), _) : (BitString k × YGarblerShare k L) × _) => g)
    (fun j st => st.2 j.succ rfl) i st

/-- Interactive two-party ABY `B2Y` protocol in the `batchOTSpec k (L × Bool)`-hybrid model. -/
noncomputable def b2yProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Protocol 2 (batchOTSpec k (L × Bool)) (b2ySchedule k L)
      (fun _ => BitString k) (TwoPartyCoins (YGarblerShare k L)) (YaoPartyType k L) where
  sampleCoins := sampleTwoPartyCoins (YGarblerShare k L)
  steps := .oracle (b2yQuery k L) (.done (b2yOutput k L))

/-- Ideal randomized two-party `B2Y` functionality: samples a fresh uniform `YGarblerShare k L`
and delivers `(g, fun j => g.label j ((x 0 + x 1) j))`. -/
noncomputable def b2yFunctionality (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    Functionality 2 (fun _ => BitString k) (YaoPartyType k L) := fun x => do
  let g ← ProbComp.uniform (YGarblerShare k L)
  return Fin.cases g (fun _ j => g.label j ((x 0 + x 1) j))

private def b2yViewOfInOut (k : ℕ) (L : Type) (i : Fin 2)
    (xi : BitString k) (yi : YaoPartyType k L i) :
    PartyView (fun _ => BitString k) (TwoPartyCoins (YGarblerShare k L))
      (b2ySchedule k L) i :=
  Fin.cases
    (fun (g : YGarblerShare k L) =>
      { input := xi
        coins := g
        received := (fun s _ => Fin.cases () (fun _ => fun j => g.label j false) s, ()) })
    (fun _ (act : Fin k → L × Bool) =>
      { input := xi
        coins := ()
        received := (fun s _ => Fin.cases () (fun _ => act) s, ()) }) i yi

/-- Static coalition simulator for `b2yProtocol`: each corrupted party deterministically
reconstructs its view from its own input and output. -/
def b2ySim (k : ℕ) (L : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (b2ySchedule k L)
      (fun _ => BitString k) (TwoPartyCoins (YGarblerShare k L)) (YaoPartyType k L) I :=
  fun xI yI => pure fun i => b2yViewOfInOut k L i.val (xI i) (yI i)

private theorem evalWith_b2yProtocol (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → BitString k) :
    (b2yProtocol k L).evalWith (batchOTWorld k (L × Bool)) x =
      (ProbComp.eval (b2yFunctionality k L x)).map fun y =>
        (fun i => b2yViewOfInOut k L i (x i) (y i), y) := by
  refine evalWith_singleOracleYao (batchOTWorld k (L × Bool)) (b2yProtocol k L) (b2yQuery k L)
    (b2yOutput k L) rfl rfl batchOTAnswer (fun _ => rfl) (fun x => x 0 + x 1)
    (b2yViewOfInOut k L) x (fun g i => ?_) (fun g i => ?_)
  · match i with
    | 0 =>
      exact partyView_singleOracle_ext rfl rfl fun s hs => match s with
        | 0 => rfl | 1 => by simp at hs
    | 1 =>
      exact partyView_singleOracle_ext rfl rfl fun s hs => match s with
        | 0 => by simp at hs
        | 1 => funext fun j => b2yBitOffer_apply g j (x 0 j) (x 1 j)
  · match i with
    | 0 => rfl
    | 1 => exact funext fun j => b2yBitOffer_apply g j (x 0 j) (x 1 j)

/-- Every execution of `b2yProtocol` in `batchOTWorld` outputs a valid `YShare k L` encoding
`x 0 + x 1`. -/
theorem b2yProtocol_correct (k : ℕ) (L : Type) [Fintype L] [Nonempty L]
    (x : Fin 2 → BitString k)
    {res : ((i : Fin 2) → PartyView (fun _ => BitString k)
      (TwoPartyCoins (YGarblerShare k L)) (b2ySchedule k L) i) ×
      ((i : Fin 2) → YaoPartyType k L i)}
    (hres : res ∈ ((b2yProtocol k L).evalWith (batchOTWorld k (L × Bool)) x).support) :
    YShare.Valid ⟨res.2 0, res.2 1⟩ (x 0 + x 1) := by
  rw [evalWith_b2yProtocol, b2yFunctionality] at hres
  supp_cases hres [ProbComp.eval_uniform] with ⟨_, ⟨g, -, rfl⟩, rfl⟩
  exact fun _ => rfl

/-- **Perfect Semi-Honest Privacy of ABY `B2Y`** in `batchOTWorld k (L × Bool)`:
`b2yProtocol k L` realizes `b2yFunctionality k L` with exact distribution equality against every
static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_b2y (k : ℕ) (L : Type) [Fintype L] [Nonempty L] :
    PerfectSemiHonestPrivate (b2yProtocol k L) (batchOTWorld k (L × Bool))
      (b2yFunctionality k L) (b2ySim k L) := fun I x => by
  simp only [idealJoint, b2ySim, map_pure, bind_pure_comp, ProbComp.eval_map,
    Protocol.realJoint, evalWith_b2yProtocol, PMF.map_comp]
  rfl

/-! ### Section 3: Boolean-to-Arithmetic (`B2A`, Section IV-E) and Composed `Y2A` (Section IV-F) -/

/-- `P₀`'s 1-out-of-2 OT offer pair for bit `j` in ABY `B2A` ([DemmlerSchneiderZohner2015],
Section IV-E, p. 7): for choice `false`, `(if b₀ then 2^j else 0) - r`; for choice `true`,
`(if b₀ then 0 else 2^j) - r`. -/
@[expose] def b2aBitOffer (k : ℕ) (j : Fin k) (b₀ : Bool) (r : ZMod (2 ^ k)) :
    Bool → ZMod (2 ^ k)
  | false => (if b₀ then (2 ^ j.val : ZMod (2 ^ k)) else 0) - r
  | true => (if b₀ then 0 else (2 ^ j.val : ZMod (2 ^ k))) - r

@[simp] theorem b2aBitOffer_apply (k : ℕ) (j : Fin k) (b₀ c : Bool) (r : ZMod (2 ^ k)) :
    b2aBitOffer k j b₀ r c = (if b₀ + c then (2 ^ j.val : ZMod (2 ^ k)) else 0) - r := by
  cases b₀ <;> cases c <;> rfl

/-- Single-bit `B2A` conversion at bit position `j` with mask `r : ZMod (2 ^ k)`. -/
@[expose] def b2aBit (k : ℕ) (j : Fin k) (b₀ b₁ : Bool) (r : ZMod (2 ^ k)) : AShare k where
  share0 := r
  share1 := b2aBitOffer k j b₀ r b₁

/-- Single-bit `B2A` correctness: `r + ((if b₀ ⊕ b₁ then 2^j else 0) - r) = (b₀ ⊕ b₁) · 2^j`. -/
theorem b2aBit_correct (k : ℕ) (j : Fin k) (b₀ b₁ : Bool) (r : ZMod (2 ^ k)) :
    (b2aBit k j b₀ b₁ r).secret = if b₀ + b₁ then (2 ^ j.val : ZMod (2 ^ k)) else 0 := by
  simp only [AShare.secret, b2aBit, b2aBitOffer_apply]
  ring

/-- Full `k`-bit ABY `B2A` conversion ([DemmlerSchneiderZohner2015], Section IV-E, p. 7):
`P₀` outputs `∑ j, r j` and `P₁` outputs `∑ j, b2aBitOffer k j (b.share0 j) (r j) (b.share1 j)`. -/
@[expose] def b2a (k : ℕ) (b : BShare k) (r : Fin k → ZMod (2 ^ k)) : AShare k where
  share0 := ∑ j : Fin k, r j
  share1 := ∑ j : Fin k, b2aBitOffer k j (b.share0 j) (r j) (b.share1 j)

/-- **ABY `B2A` Correctness**: `(b2a k b r).secret = bitsEquivZMod k b.secret`. -/
theorem b2a_correct (k : ℕ) (b : BShare k) (r : Fin k → ZMod (2 ^ k)) :
    (b2a k b r).secret = bitsEquivZMod k b.secret := by
  rw [AShare.secret, b2a, ← Finset.sum_add_distrib, bitsEquivZMod_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [b2aBitOffer_apply, add_sub_cancel, BShare.secret, Pi.add_apply]
  rfl

/-- Schedule of `b2aProtocol`: one batched `k`-OT call over `ZMod (2 ^ k)`. -/
@[expose, reducible] def b2aSchedule (k : ℕ) :
    Schedule 2 (batchOTSpec k (ZMod (2 ^ k))) :=
  [.oracle () (Function.Embedding.refl (Fin 2))]

private def b2aQuery (k : ℕ) (s : Fin ((batchOTSpec k (ZMod (2 ^ k))).arity ()))
    (st : BitString k ×
      TwoPartyCoins (Fin k → ZMod (2 ^ k)) (Function.Embedding.refl (Fin 2) s)) :
    (batchOTSpec k (ZMod (2 ^ k))).Query () s :=
  Fin.cases
    (fun (st : BitString k × (Fin k → ZMod (2 ^ k))) j c =>
      b2aBitOffer k j (st.1 j) (st.2 j) c)
    (fun _ st => st.1) s st

private def b2aOutput (k : ℕ) (i : Fin 2)
    (st : (BitString k × TwoPartyCoins (Fin k → ZMod (2 ^ k)) i) ×
      (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
        (Function.Embedding.refl (Fin 2))).Received i) : ZMod (2 ^ k) :=
  Fin.cases
    (fun (((_, r), _) : (BitString k × (Fin k → ZMod (2 ^ k))) × _) => ∑ j : Fin k, r j)
    (fun j st => ∑ m : Fin k, st.2 j.succ rfl m) i st

/-- Interactive two-party ABY `B2A` protocol in the `batchOTSpec k (ZMod (2 ^ k))`-hybrid model. -/
noncomputable def b2aProtocol (k : ℕ) :
    Protocol 2 (batchOTSpec k (ZMod (2 ^ k))) (b2aSchedule k)
      (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k)))
      (fun _ => ZMod (2 ^ k)) where
  sampleCoins := sampleTwoPartyCoins (Fin k → ZMod (2 ^ k))
  steps := .oracle (b2aQuery k) (.done (b2aOutput k))

/-- Ideal randomized two-party `B2A` functionality: outputs uniform additive shares in `ZMod (2^k)`
summing to `bitsEquivZMod k (x 0 + x 1)`. -/
noncomputable def b2aFunctionality (k : ℕ) :
    Functionality 2 (fun _ => BitString k) (fun _ => ZMod (2 ^ k)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (bitsEquivZMod k (x 0 + x 1))

private def b2aRecv (k : ℕ) (i : Fin 2) (t : Fin k → ZMod (2 ^ k)) :
    (Round.oracle (spec := batchOTSpec k (ZMod (2 ^ k))) ()
      (Function.Embedding.refl (Fin 2))).Received i :=
  fun s _ => Fin.cases () (fun _ => t) s

private def b2aView0 (k : ℕ) (b₀ : BitString k) (r : Fin k → ZMod (2 ^ k)) :
    PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k)))
      (b2aSchedule k) 0 where
  input := b₀
  coins := r
  received := (b2aRecv k 0 (fun _ => 0), ())

private def b2aView1 (k : ℕ) (b₁ : BitString k) (t : Fin k → ZMod (2 ^ k)) :
    PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k)))
      (b2aSchedule k) 1 where
  input := b₁
  coins := ()
  received := (b2aRecv k 1 t, ())

private def b2aRealView (k : ℕ) (x : Fin 2 → BitString k) (r : Fin k → ZMod (2 ^ k)) :
    (i : Fin 2) → PartyView (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k)))
      (b2aSchedule k) i
  | 0 => b2aView0 k (x 0) r
  | 1 => b2aView1 k (x 1) (fun j => b2aBitOffer k j (x 0 j) (r j) (x 1 j))

private def b2aRealOut (k : ℕ) (x : Fin 2 → BitString k) (r : Fin k → ZMod (2 ^ k)) :
    Fin 2 → ZMod (2 ^ k) :=
  Fin.cases (b2a k ⟨x 0, x 1⟩ r).share0 (fun _ => (b2a k ⟨x 0, x 1⟩ r).share1)

private theorem evalWith_b2aProtocol (k : ℕ) (x : Fin 2 → BitString k) :
    (b2aProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x =
      (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map fun r =>
        (b2aRealView k x r, b2aRealOut k x r) := by
  rw [Protocol.evalWith_eq, b2aProtocol, eval_pi_sampleTwoPartyCoins]
  simp only [pmf_norm, Protocol.outputOfView, batchOTWorld, Steps.evalWith_oracle,
    Steps.evalWith_done, Steps.outputAt]
  change (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map _ = _
  refine congrArg (PMF.map · (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k)))) (funext fun r => ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · match i with
    | 0 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => rfl
      | 1 => simp at hs
    | 1 =>
      refine PartyView.ext rfl rfl (Prod.ext ?_ rfl)
      refine Round.received_oracle_ext fun s hs => ?_
      match s with
      | 0 => simp at hs
      | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl

/-- Every execution of `b2aProtocol` in `batchOTWorld` outputs valid arithmetic shares summing to
`bitsEquivZMod k (x 0 + x 1)`. -/
theorem b2aProtocol_correct (k : ℕ) (x : Fin 2 → BitString k)
    {res : ((i : Fin 2) → PartyView (fun _ => BitString k)
      (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) i) ×
      (Fin 2 → ZMod (2 ^ k))}
    (hres : res ∈ ((b2aProtocol k).evalWith (batchOTWorld k (ZMod (2 ^ k))) x).support) :
    res.2 0 + res.2 1 = bitsEquivZMod k (x 0 + x 1) := by
  rw [evalWith_b2aProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨r, -, rfl⟩ := hres
  exact b2a_correct k ⟨x 0, x 1⟩ r

/-- Static coalition simulator for `b2aProtocol` (all `k : ℕ` and all coalitions
`I : Finset (Fin 2)`): for `k ≠ 0`, samples additive shares of the corrupted party's output via
`ProbComp.sampleAdditiveShares k`; for `k = 0`, returns the unique empty-vector views over
`ZMod 1`. -/
noncomputable def b2aSim (k : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (b2aSchedule k)
      (fun _ => BitString k) (TwoPartyCoins (Fin k → ZMod (2 ^ k)))
      (fun _ => ZMod (2 ^ k)) I := fun xI yI =>
  if hk : k = 0 then
    pure fun i =>
      match hi : i.val with
      | 0 => b2aView0 k (xI ⟨0, hi ▸ i.property⟩) (fun _ => 0)
      | 1 => b2aView1 k (xI ⟨1, hi ▸ i.property⟩) (fun _ => 0)
  else
    have : NeZero k := ⟨hk⟩
    if h0 : (0 : Fin 2) ∈ I then do
      let r ← ProbComp.sampleAdditiveShares k (yI ⟨0, h0⟩)
      return fun i =>
        match hi : i.val with
        | 0 => b2aView0 k (xI ⟨0, h0⟩) r
        | 1 =>
          have h1 : (1 : Fin 2) ∈ I := hi ▸ i.property
          b2aView1 k (xI ⟨1, h1⟩)
            (fun j => b2aBitOffer k j (xI ⟨0, h0⟩ j) (r j) (xI ⟨1, h1⟩ j))
    else if h1 : (1 : Fin 2) ∈ I then do
      let t ← ProbComp.sampleAdditiveShares k (yI ⟨1, h1⟩)
      return fun i =>
        match hi : i.val with
        | 0 => (h0 (hi ▸ i.property)).elim
        | 1 => b2aView1 k (xI ⟨1, h1⟩) t
    else
      pure fun i =>
        match hi : i.val with
        | 0 => (h0 (hi ▸ i.property)).elim
        | 1 => (h1 (hi ▸ i.property)).elim

private theorem b2aRealOut_eq_finCases (k : ℕ) (x : Fin 2 → BitString k)
    (r : Fin k → ZMod (2 ^ k)) :
    b2aRealOut k x r =
      Fin.cases (∑ j : Fin k, r j) (fun _ => bitsEquivZMod k (x 0 + x 1) - ∑ j : Fin k, r j) := by
  have hsum : b2aRealOut k x r 0 + b2aRealOut k x r 1 = bitsEquivZMod k (x 0 + x 1) :=
    b2a_correct k ⟨x 0, x 1⟩ r
  ext i
  fin_cases i
  · rfl
  · change b2aRealOut k x r 1 = bitsEquivZMod k (x 0 + x 1) - ∑ j : Fin k, r j
    have h0 : b2aRealOut k x r 0 = ∑ j : Fin k, r j := rfl
    rw [← h0, ← hsum, add_sub_cancel_left]

private theorem bind_sampleAdditiveShares_pure {k : ℕ} [NeZero k] {α : Type*}
    (f : (Fin k → ZMod (2 ^ k)) → ZMod (2 ^ k) → α) :
    ((PMF.uniformOfFintype (ZMod (2 ^ k))).bind fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares k u)).bind fun r => PMF.pure (f r u)) =
    (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map fun r => f r (∑ j : Fin k, r j) := by
  have hpi := ProbComp.eval_uniform_pi_sum_eq_bind_sampleAdditiveShares k (G := ZMod (2 ^ k))
  simp only [ProbComp.eval_uniform] at hpi
  have h := congrArg (PMF.map fun p => f p.1 p.2) hpi
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  exact h.symm

/-- **Perfect Semi-Honest Privacy of ABY `B2A`** in `batchOTWorld k (ZMod (2 ^ k))`:
for every `k : ℕ`, `b2aProtocol k` realizes `b2aFunctionality k` with exact distribution equality
against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_b2a (k : ℕ) :
    PerfectSemiHonestPrivate (b2aProtocol k) (batchOTWorld k (ZMod (2 ^ k)))
      (b2aFunctionality k) (b2aSim k) := by
  intro I x
  by_cases hk : k = 0
  · subst hk
    have : Subsingleton (ZMod (2 ^ 0)) := show Subsingleton (ZMod 1) from inferInstance
    have : Subsingleton (((i : I) → PartyView (fun _ => BitString 0)
        (TwoPartyCoins (Fin 0 → ZMod (2 ^ 0))) (b2aSchedule 0) i.val) ×
        (Fin 2 → ZMod (2 ^ 0))) := ⟨fun p q => Prod.ext (funext fun ⟨i, _⟩ => match i with
      | 0 => partyView_singleOracle_ext (funext fun j => j.elim0) (funext fun j => j.elim0)
          fun s hs => match s with | 0 => rfl | 1 => by simp at hs
      | 1 => partyView_singleOracle_ext (funext fun j => j.elim0) rfl
          fun s hs => match s with | 0 => by simp at hs | 1 => funext fun j => j.elim0)
      (funext fun _ => Subsingleton.elim _ _)⟩
    ext a
    have heq : ∀ p : PMF _, p a = 1 := fun p =>
      (tsum_eq_single a fun b hb => (hb (Subsingleton.elim b a)).elim).symm.trans p.tsum_coe
    exact (heq _).trans (heq _).symm
  have : NeZero k := ⟨hk⟩
  set target : ZMod (2 ^ k) := bitsEquivZMod k (x 0 + x 1)
  set d : Fin k → ZMod (2 ^ k) := fun j =>
    if (x 0 + x 1) j then (2 ^ j.val : ZMod (2 ^ k)) else 0
  let outOf : ZMod (2 ^ k) → Fin 2 → ZMod (2 ^ k) := fun u => Fin.cases u (fun _ => target - u)
  rw [Protocol.realJoint, evalWith_b2aProtocol, PMF.map_comp, eval_idealJoint,
    b2aFunctionality, ProbComp.eval_sampleAdditiveShares_two target, PMF.bind_map]
  by_cases h0 : (0 : Fin 2) ∈ I
  · simp only [b2aSim, dite_eq_right hk, dite_eq_left h0, pmf_norm]
    refine (Eq.trans ?_ (bind_sampleAdditiveShares_pure
      (fun r u => (I.restrict (b2aRealView k x r), outOf u)))).trans
      (congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (b2aRealOut_eq_finCases k x r).symm))
    exact congrArg _ (funext fun u₀ => congrArg _ (funext fun r => congrArg PMF.pure
      (Prod.ext (funext fun ⟨i, _⟩ => match i with | 0 => rfl | 1 => rfl) rfl)))
  · by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [b2aSim, dite_eq_right hk, dite_eq_right h0, dite_eq_left h1, pmf_norm]
      let view1 : (Fin k → ZMod (2 ^ k)) → (i : I) → PartyView (fun _ => BitString k)
          (TwoPartyCoins (Fin k → ZMod (2 ^ k))) (b2aSchedule k) i.val :=
        fun t i => match hi : i.val with
          | 0 => (h0 (hi ▸ i.property)).elim | 1 => b2aView1 k (x 1) t
      trans (PMF.uniformOfFintype (Fin k → ZMod (2 ^ k))).map
          (fun t => (view1 t, outOf (target - ∑ j : Fin k, t j)))
      · rw [← bind_sampleAdditiveShares_pure (fun t v => (view1 t, outOf (target - v)))]
        relabel_uniform (Equiv.subLeft target) with v
        simp only [Equiv.subLeft_apply, sub_sub_cancel]
        rfl
      relabel_uniform (Equiv.subLeft d) with r
      refine Prod.ext (funext fun ⟨i, hi⟩ => match i with
        | 0 => (h0 hi).elim
        | 1 => congrArg (b2aView1 k (x 1)) (funext fun j => by
            simp only [b2aBitOffer_apply, Equiv.subLeft_apply, Pi.sub_apply, d, Pi.add_apply,
              sub_sub_cancel])) ?_
      rw [b2aRealOut_eq_finCases]
      simp only [outOf, Prod.map, id_eq, Equiv.subLeft_apply, Pi.sub_apply,
        Finset.sum_sub_distrib, d, ← bitsEquivZMod_eq_sum, target, sub_sub_cancel]
    · simp only [b2aSim, dite_eq_right hk, dite_eq_right h0, dite_eq_right h1, pmf_norm]
      have hempty : ∀ i : I, False := fun ⟨i, hi⟩ => match i with | 0 => h0 hi | 1 => h1 hi
      have hconst := bind_sampleAdditiveShares_pure (k := k)
        (fun _ u => (I.restrict (b2aRealView k x (fun _ => 0)), outOf u))
      simp only [PMF.bind_const] at hconst
      refine (Eq.trans ?_ hconst).trans (congrArg (PMF.map · _) (funext fun r =>
        Prod.ext (funext fun i => (hempty i).elim) (b2aRealOut_eq_finCases k x r).symm))
      exact congrArg _ (funext fun u₀ => congrArg PMF.pure
        (Prod.ext (funext fun i => (hempty i).elim) rfl))

/-- ABY's preferred Yao-to-Arithmetic conversion ([DemmlerSchneiderZohner2015], Section IV-F,
p. 8): zero-communication `y2b` followed by OT-based `b2a`. -/
@[expose] def y2aViaB2A (k : ℕ) {L : Type} (y : YShare k L) (r : Fin k → ZMod (2 ^ k)) :
    AShare k :=
  b2a k (y2b y) r

/-- **ABY `Y2A` (`B2A ∘ Y2B`) Correctness**: on any valid `YShare k L` encoding `x`,
`(y2aViaB2A k y r).secret = bitsEquivZMod k x`. -/
theorem y2aViaB2A_correct (k : ℕ) {L : Type} {y : YShare k L} {x : BitString k}
    (hv : y.Valid x) (r : Fin k → ZMod (2 ^ k)) :
    (y2aViaB2A k y r).secret = bitsEquivZMod k x := by
  rw [y2aViaB2A, b2a_correct, y2b_correct hv]

end Cslib.Crypto.Protocols.MPC.ABY
