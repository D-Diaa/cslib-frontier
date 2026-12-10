/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
public import CslibFrontier.Foundations.GroupTheory.Perm.FiveCycle
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Private Simultaneous Messages (FKN '94) and Branching-Program `NC¹` Protocols (IK '97)

Formalizes the Private Simultaneous Messages (PSM) model of Feige, Kilian, and Naor
[FeigeKilianNaor1994] and Ishai and Kushilevitz's branching-program randomization for `NC¹`
[IshaiKushilevitz1997] via Barrington's `S₅` theorem [Barrington1989]. Conditional Disclosure of
Secrets (CDS) and `AccessScheme` bridges are in `CslibFrontier/Crypto/Protocols/MPC/CDS.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.PSMScheme`, `PSMScheme.msg`, `PSMScheme.msgDist`, `PSMScheme.outDist`,
  `PSMScheme.IsCorrect`, `PSMScheme.IsPerfectlyPrivate`: non-interactive multiparty PSM model.
* `Cslib.Crypto.Protocols.MPC.psmOfEncScheme`: embedding of deterministic private-key encryption
  into 1-party PSM.
* `Cslib.Crypto.Protocols.MPC.fknAddPSM`, `fknEqPSM`, `fknTruthTablePSM`: additive PSM over any
  finite abelian group, equality PSM over `ZMod p` (`c ∈ (ZMod p)ˣ`), and universal 2-party
  truth-table PSM for arbitrary `f : X × Y → Bool` [FeigeKilianNaor1994].
* `Cslib.Crypto.Protocols.MPC.kilianMonoidPSM`, `kilianFiberEquiv`, `kilianSim`,
  `psmBranchingProgramOfMonoid`: group/monoid-program PSM with exact fiber bijection onto
  `{g | prod g = P.eval x}` and layered `BranchingProgram` translation [IshaiKushilevitz1997].

## Main results

* `Cslib.Crypto.Protocols.MPC.PSMScheme.isPerfectlyPrivate_iff_eq_of_eval_eq`,
  `PSMScheme.isPerfectlyPrivate_iff_forall_toOuterMeasure`,
  `psmOfEncScheme_isPerfectlyPrivate_iff_perfectlySecret`: simulation privacy equivalences and
  connection to Shannon perfect secrecy ([BonehShoup2023], [KatzLindell2020]).
* `Cslib.Crypto.Protocols.MPC.fknAddPSM_correct`, `fknAddPSM_private`,
  `fknAddPSM_alice_perfectlySecret`: exact correctness, perfect privacy, and perfect secrecy of
  Alice's additive share.
* `Cslib.Crypto.Protocols.MPC.fknEqPSM_correct`, `fknEqPSM_private`: exact correctness and perfect
  privacy for equality over `ZMod p` (guarded by `c ∈ (ZMod p)ˣ`).
* `Cslib.Crypto.Protocols.MPC.fknTruthTablePSM_correct`, `fknTruthTablePSM_private`,
  `fknTruthTablePSM_comm_card`, `fknTruthTablePSM_comm_bits`: exact correctness, perfect privacy,
  and `|Y| + ⌈log₂ |Y|⌉ + 1`-bit communication bound for universal 2-party PSM.
* `Cslib.Crypto.Protocols.MPC.kilianMonoidPSM_correct`, `kilianMonoidPSM_private`,
  `psmBranchingProgramOfMonoid_spec`, `barrington_and_not_psm`, `barrington_nc1_psm`: correctness
  and fiber-uniform privacy for monoid programs, and polynomial-length PSM for every language in
  `NC 1` via [Barrington1989] over `Equiv.Perm (Fin 5)`.

## Implementation notes

* Bibliographic metadata for [FeigeKilianNaor1994], [IshaiKushilevitz1997], and [Barrington1989]
  comes from Crossref and OpenAlex records; the primary PDFs were not inspected locally, so
  internal theorem, section, and page locators are omitted and `CslibFrontierResults` registration
  is deferred.

## References

* [U. Feige, J. Kilian, M. Naor, *A minimal model for secure computation (extended
  abstract)*][FeigeKilianNaor1994], STOC 1994, pp. 554–563.
* [Y. Ishai, E. Kushilevitz, *Private simultaneous messages protocols with
  applications*][IshaiKushilevitz1997], ISTCS 1997, pp. 174–183.
* [D. A. Mix Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989], J. Comput. Syst. Sci. 38(1), pp. 150–164, 1989.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.BranchingPrograms Cslib.Circuits.Boolean
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### 0. Two-Party Dependent Tuple and Permutation Helpers -/

/-- Dependent two-party family assigning `A` to party `0` and `B` to party `1`. -/
@[expose] def psmPairType.{u} (A B : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B

/-- Dependent two-party tuple indexed by `Fin 2`. -/
@[expose] def psmPair.{u} {A B : Type u} (a : A) (b : B) : ∀ i : Fin 2, psmPairType A B i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

/-! ### 1. Private Simultaneous Messages (PSM) Model and Privacy Equivalences -/

/-- A Private Simultaneous Messages (PSM) protocol with party index set `ι`, input types `X`,
message types `M`, shared randomness `R` drawn from `randDist`, local encoders `enc`, and
referee decoder `dec` ([FeigeKilianNaor1994]). -/
structure PSMScheme (ι : Type*) (X M : ι → Type*) (R Y : Type*) where
  /-- Joint distribution of the common randomness shared among all parties. -/
  randDist : PMF R
  /-- Party `i`'s deterministic message encoder taking its private input and shared randomness. -/
  enc : ∀ i, X i → R → M i
  /-- Referee's deterministic decoder mapping the tuple of received messages to an output. -/
  dec : (∀ i, M i) → Y

namespace PSMScheme

variable {ι : Type*} {X M : ι → Type*} {R Y : Type*}

/-- Deterministic message tuple produced on input tuple `x` and randomness `r`. -/
@[expose] def msg (S : PSMScheme ι X M R Y) (x : ∀ i, X i) (r : R) : ∀ i, M i :=
  fun i => S.enc i (x i) r

/-- Distribution of the message tuple observed by the referee on input `x`. -/
@[expose] noncomputable def msgDist (S : PSMScheme ι X M R Y) (x : ∀ i, X i) :
    PMF (∀ i, M i) :=
  S.randDist.map (S.msg x)

/-- Distribution of the referee's decoded output on input `x`. -/
@[expose] noncomputable def outDist (S : PSMScheme ι X M R Y) (x : ∀ i, X i) : PMF Y :=
  (S.msgDist x).map S.dec

/-- Exact correctness of a PSM scheme for `f`: every message tuple in the support of `msgDist x`
decodes to `f x`. -/
@[expose] def IsCorrect (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) : Prop :=
  ∀ x m, m ∈ (S.msgDist x).support → S.dec m = f x

/-- Perfect simulation privacy of a PSM scheme for `f`: there exists a simulator `Sim` depending
only on the output `f x` whose output distribution equals `msgDist x` for every input `x`. -/
@[expose] def IsPerfectlyPrivate (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) : Prop :=
  ∃ Sim : Y → PMF (∀ i, M i), ∀ x, S.msgDist x = Sim (f x)

/-- Correctness holds iff every randomness outcome in `randDist.support` decodes to `f x`. -/
theorem isCorrect_iff_forall_support (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ ∀ x r, r ∈ S.randDist.support → S.dec (S.msg x r) = f x := by
  constructor
  · intro h x r hr
    exact h x (S.msg x r) ((PMF.mem_support_map_iff _ _ _).mpr ⟨r, hr, rfl⟩)
  · intro h x m hm
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    exact h x r hr

/-- Universal deterministic decoding implies exact PSM correctness. -/
theorem isCorrect_of_forall (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y)
    (h : ∀ x r, S.dec (S.msg x r) = f x) : S.IsCorrect f :=
  (S.isCorrect_iff_forall_support f).mpr fun x r _ => h x r

/-- Correctness is equivalent to the output distribution being the point mass at `f x`. -/
theorem isCorrect_iff_outDist_eq_pure (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ ∀ x, S.outDist x = PMF.pure (f x) :=
  forall_congr' fun x => (map_eq_pure_iff (p := S.msgDist x) (f := S.dec) (b := f x)).symm

/-- Perfect privacy implies equal message distributions on inputs with equal outputs. -/
theorem msgDist_eq_of_isPerfectlyPrivate {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    (hpriv : S.IsPerfectlyPrivate f) {x x' : ∀ i, X i} (hfx : f x = f x') :
    S.msgDist x = S.msgDist x' := by
  obtain ⟨Sim, hSim⟩ := hpriv
  rw [hSim x, hSim x', hfx]

/-- **PSM Privacy Characterization**: when the message tuple space is nonempty, perfect
simulation privacy is equivalent to identical message distributions on every pair of inputs
having the same function value. -/
theorem isPerfectlyPrivate_iff_eq_of_eval_eq [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔ ∀ x x', f x = f x' → S.msgDist x = S.msgDist x' := by
  classical
  constructor
  · intro h x x' hfx
    exact S.msgDist_eq_of_isPerfectlyPrivate h hfx
  · intro h
    obtain ⟨m₀⟩ := ‹Nonempty (∀ i, M i)›
    refine ⟨Function.extend f S.msgDist (fun _ => PMF.pure m₀), fun x => ?_⟩
    have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
    dsimp only [Function.extend]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact h x hex.choose hex.choose_spec.symm

/-- Corollary of `isPerfectlyPrivate_iff_eq_of_eval_eq` assuming nonempty input space. -/
theorem isPerfectlyPrivate_iff_eq_of_eval_eq_of_nonempty_input [Nonempty (∀ i, X i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔ ∀ x x', f x = f x' → S.msgDist x = S.msgDist x' := by
  obtain ⟨x₀⟩ := ‹Nonempty (∀ i, X i)›
  obtain ⟨r₀, _⟩ := S.randDist.support_nonempty
  have : Nonempty (∀ i, M i) := ⟨S.msg x₀ r₀⟩
  exact S.isPerfectlyPrivate_iff_eq_of_eval_eq f

/-- Event-probability characterization of PSM perfect privacy (cf. [BonehShoup2023], Theorem 2.3
and `EncScheme.ciphertextIndist_iff_forall_toOuterMeasure`). -/
theorem isPerfectlyPrivate_iff_forall_toOuterMeasure [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔
      ∀ (E : Set (∀ i, M i)) (x x' : ∀ i, X i), f x = f x' →
        (S.msgDist x).toOuterMeasure E = (S.msgDist x').toOuterMeasure E := by
  rw [S.isPerfectlyPrivate_iff_eq_of_eval_eq f]
  constructor
  · intro h E x x' hfx
    rw [h x x' hfx]
  · intro h x x' hfx
    exact PMF.toOuterMeasure_injective (MeasureTheory.OuterMeasure.ext fun E => h E x x' hfx)

end PSMScheme

/-- Embed a deterministic private-key encryption scheme into a 1-party PSM protocol computing the
constant function `fun _ => ()`. -/
@[expose] def psmOfEncScheme {M K C : Type*} (gen : PMF K) (enc : K → M → C) :
    PSMScheme Unit (fun _ => M) (fun _ => C) K Unit where
  randDist := gen
  enc _ m r := enc r m
  dec _ := ()

/-- A deterministic Shannon cipher `EncScheme.ofPure gen enc dec h` is perfectly secret iff its
corresponding 1-party constant-output PSM is perfectly private. -/
theorem psmOfEncScheme_isPerfectlyPrivate_iff_perfectlySecret.{u} {M K C : Type u} [Nonempty C]
    (gen : PMF K) (enc : K → M → C) (dec : K → C → M)
    (h : ∀ k, Function.LeftInverse (dec k) (enc k)) :
    (psmOfEncScheme gen enc).IsPerfectlyPrivate (fun _ => ()) ↔
      (EncScheme.ofPure gen enc dec h).PerfectlySecret := by
  rw [(psmOfEncScheme gen enc).isPerfectlyPrivate_iff_eq_of_eval_eq (fun _ => ()),
    EncScheme.perfectlySecret_iff_ciphertextIndist]
  let eC : (Unit → C) ≃ C := Equiv.funUnique Unit C
  have hmap (m : M) :
      ((psmOfEncScheme gen enc).msgDist (fun _ => m)).map eC =
        (EncScheme.ofPure gen enc dec h).ciphertextDist m := by
    rw [EncScheme.ciphertextDist_ofPure, PSMScheme.msgDist, PMF.map_comp]
    rfl
  constructor
  · intro hpriv m₀ m₁
    rw [← hmap m₀, ← hmap m₁, hpriv (fun _ => m₀) (fun _ => m₁) rfl]
  · intro hci x x' _
    have hx : x = fun _ => x () := funext fun () => rfl
    have hx' : x' = fun _ => x' () := funext fun () => rfl
    rw [hx, hx']
    exact map_injective eC.injective ((hmap (x ())).trans ((hci (x ()) (x' ())).trans
      (hmap (x' ())).symm))

/-! ### 2. FKN '94 Primitives and Universal 2-Party PSM -/

section FKN94

/-- **FKN '94 Additive PSM**: over any finite abelian group `G`, Alice sends `x + r` and Bob
sends `y - r` for uniform shared `r : G`; the referee outputs their sum `x + y`. -/
@[expose] noncomputable def fknAddPSM (G : Type*) [AddCommGroup G] [Fintype G] [Nonempty G] :
    PSMScheme (Fin 2) (fun _ => G) (fun _ => G) G G where
  randDist := PMF.uniformOfFintype G
  enc
    | ⟨0, _⟩, x, r => x + r
    | ⟨1, _⟩, y, r => y - r
  dec m := m 0 + m 1

/-- `fknAddPSM` is exactly correct for group addition `x 0 + x 1`. -/
theorem fknAddPSM_correct (G : Type*) [AddCommGroup G] [Fintype G] [Nonempty G] :
    (fknAddPSM G).IsCorrect (fun x : Fin 2 → G => x 0 + x 1) := by
  refine (fknAddPSM G).isCorrect_of_forall _ fun x r => ?_
  change (x 0 + r) + (x 1 - r) = x 0 + x 1
  abel

/-- `fknAddPSM` is perfectly private for group addition `x 0 + x 1`. -/
theorem fknAddPSM_private (G : Type*) [AddCommGroup G] [Fintype G] [Nonempty G] :
    (fknAddPSM G).IsPerfectlyPrivate (fun x : Fin 2 → G => x 0 + x 1) := by
  refine ⟨fun s => (PMF.uniformOfFintype G).map (fun u => ![u, s - u]), fun x => ?_⟩
  dsimp only [PSMScheme.msgDist, fknAddPSM]
  relabel_uniform (Equiv.addLeft (x 0)) with r
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ =>
    change x 1 - r = x 0 + x 1 - (x 0 + r)
    abel

/-- Alice's single message `x + r` in `fknAddPSM` is a perfectly secret additive one-time pad. -/
theorem fknAddPSM_alice_perfectlySecret.{u} (G : Type u) [AddCommGroup G] [Fintype G]
    [Nonempty G] :
    (EncScheme.ofPure (PMF.uniformOfFintype G) (fun r x : G => x + r) (fun r c : G => c - r)
      (fun r x => add_sub_cancel_right x r)).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  refine EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique _ _ _ fun x c => ?_
  refine ⟨c - x, by abel, fun r hr => ?_⟩
  have := congrArg (· - x) hr
  simpa [add_sub_cancel_left] using this

/-- **FKN '94 Equality PSM over `ZMod p`**: with `p` prime, parties draw uniform shared
`(c, r) ∈ (ZMod p)ˣ × ZMod p` (`c` is a nonzero unit to preserve correctness on `x ≠ y`),
Alice sends `c * x + r`, Bob sends `-c * y - r`, and the referee tests whether their sum is `0`. -/
@[expose] noncomputable def fknEqPSM (p : ℕ) [Fact p.Prime] :
    PSMScheme (Fin 2) (fun _ => ZMod p) (fun _ => ZMod p) ((ZMod p)ˣ × ZMod p) Bool where
  randDist := PMF.uniformOfFintype ((ZMod p)ˣ × ZMod p)
  enc
    | ⟨0, _⟩, x, cr => (cr.1 : ZMod p) * x + cr.2
    | ⟨1, _⟩, y, cr => -((cr.1 : ZMod p) * y) - cr.2
  dec m := decide (m 0 + m 1 = 0)

/-- `fknEqPSM` is exactly correct for equality `decide (x 0 = x 1)`. -/
theorem fknEqPSM_correct (p : ℕ) [Fact p.Prime] :
    (fknEqPSM p).IsCorrect (fun x : Fin 2 → ZMod p => decide (x 0 = x 1)) := by
  refine (fknEqPSM p).isCorrect_of_forall _ fun x cr => ?_
  change decide (((cr.1 : ZMod p) * x 0 + cr.2) + (-((cr.1 : ZMod p) * x 1) - cr.2) = 0) =
    decide (x 0 = x 1)
  have hsum : ((cr.1 : ZMod p) * x 0 + cr.2) + (-((cr.1 : ZMod p) * x 1) - cr.2) =
      (cr.1 : ZMod p) * (x 0 - x 1) := by ring
  rw [hsum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_left cr.1.ne_zero, Or.inr⟩

/-- Explicit simulator for `fknEqPSM`: on `true` outputs uniform `![a, -a]`; on `false` outputs
`![a, c' - a]` for uniform `(c', a) ∈ (ZMod p)ˣ × ZMod p`. -/
@[expose] noncomputable def fknEqSim (p : ℕ) [Fact p.Prime] (b : Bool) :
    PMF (Fin 2 → ZMod p) :=
  if b then
    (PMF.uniformOfFintype (ZMod p)).map (fun a => ![a, -a])
  else
    (PMF.uniformOfFintype ((ZMod p)ˣ × ZMod p)).map
      (fun p' => ![p'.2, (p'.1 : ZMod p) - p'.2])

private theorem fknEqPSM_msgDist_eq (p : ℕ) [Fact p.Prime] (x : Fin 2 → ZMod p)
    (hx : x 0 = x 1) : (fknEqPSM p).msgDist x = fknEqSim p true := by
  let e : (ZMod p)ˣ × ZMod p ≃ (ZMod p)ˣ × ZMod p :=
    { toFun := fun cr => (cr.1, (cr.1 : ZMod p) * x 0 + cr.2)
      invFun := fun ca => (ca.1, ca.2 - (ca.1 : ZMod p) * x 0)
      left_inv := fun ⟨c, r⟩ => Prod.ext rfl (by ring)
      right_inv := fun ⟨c, a⟩ => Prod.ext rfl (by ring) }
  have hcomp : (fknEqPSM p).msg x = (fun a => ![a, -a]) ∘ Prod.snd ∘ e := by
    funext ⟨c, r⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change -((c : ZMod p) * x 1) - r = -((c : ZMod p) * x 0 + r)
      rw [hx]
      ring
  rw [PSMScheme.msgDist, hcomp, ← PMF.map_comp, ← PMF.map_comp]
  change PMF.map (fun a => ![a, -a])
    (PMF.map Prod.snd ((PMF.uniformOfFintype ((ZMod p)ˣ × ZMod p)).map e)) = fknEqSim p true
  rw [PMF.uniformOfFintype_map_equiv, uniformOfFintype_prod_map_snd]
  rfl

private theorem fknEqPSM_msgDist_ne (p : ℕ) [Fact p.Prime] (x : Fin 2 → ZMod p)
    (hx : x 0 ≠ x 1) : (fknEqPSM p).msgDist x = fknEqSim p false := by
  let ud : (ZMod p)ˣ := Units.mk0 (x 0 - x 1) (sub_ne_zero.mpr hx)
  let e : (ZMod p)ˣ × ZMod p ≃ (ZMod p)ˣ × ZMod p :=
    { toFun := fun cr => (cr.1 * ud, (cr.1 : ZMod p) * x 0 + cr.2)
      invFun := fun ca => (ca.1 * ud⁻¹, ca.2 - ((ca.1 * ud⁻¹ : (ZMod p)ˣ) : ZMod p) * x 0)
      left_inv := fun ⟨c, r⟩ => Prod.ext (mul_inv_cancel_right c ud) (by
        simp only [mul_inv_cancel_right]
        ring)
      right_inv := fun ⟨c, a⟩ => Prod.ext (inv_mul_cancel_right c ud) (by ring) }
  have hcomp : (fknEqPSM p).msg x =
      (fun p' : (ZMod p)ˣ × ZMod p => ![p'.2, (p'.1 : ZMod p) - p'.2]) ∘ e := by
    funext ⟨c, r⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change -((c : ZMod p) * x 1) - r =
        (((c * ud : (ZMod p)ˣ) : ZMod p)) - ((c : ZMod p) * x 0 + r)
      simp only [Units.val_mul, ud, Units.val_mk0]
      ring
  rw [PSMScheme.msgDist, hcomp]
  dsimp only [fknEqPSM, fknEqSim]
  simp only [Bool.false_eq_true, ↓reduceIte]
  relabel_uniform e with cr

/-- `fknEqPSM` is perfectly private for equality `decide (x 0 = x 1)`. -/
theorem fknEqPSM_private (p : ℕ) [Fact p.Prime] :
    (fknEqPSM p).IsPerfectlyPrivate (fun x : Fin 2 → ZMod p => decide (x 0 = x 1)) := by
  refine ⟨fknEqSim p, fun x => ?_⟩
  by_cases hx : x 0 = x 1
  · simp only [hx, decide_true]
    exact fknEqPSM_msgDist_eq p x hx
  · simp only [hx, decide_false]
    exact fknEqPSM_msgDist_ne p x hx

/-- **FKN '94 Universal 2-Party Truth-Table PSM**: for any Boolean function `f : X × Y → Bool`
with finite `Y`, shared randomness is `(π, mask) ∈ Perm Y × (Y → Bool)`. Alice sends the masked
permuted row `z ↦ mask z ⊕ f (x, π⁻¹ z)` (`|Y|` bits), Bob sends `(π y, mask (π y))`
(`⌈log₂ |Y|⌉ + 1` bits), and the referee XORs `T (π y)` with `mask (π y)`. -/
@[expose] noncomputable def fknTruthTablePSM.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y]
    (f : X × Y → Bool) :
    PSMScheme (Fin 2) (psmPairType X Y) (psmPairType (Y → Bool) (Y × Bool))
      (Equiv.Perm Y × (Y → Bool)) Bool where
  randDist := PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))
  enc
    | ⟨0, _⟩, x, rm => fun z => xor (rm.2 z) (f (x, rm.1.symm z))
    | ⟨1, _⟩, y, rm => (rm.1 y, rm.2 (rm.1 y))
  dec m := xor (m 0 (m 1).1) (m 1).2

/-- `fknTruthTablePSM` is exactly correct for any `f : X × Y → Bool`. -/
theorem fknTruthTablePSM_correct.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y]
    (f : X × Y → Bool) :
    (fknTruthTablePSM f).IsCorrect (fun xy => f (xy 0, xy 1)) := by
  refine (fknTruthTablePSM f).isCorrect_of_forall _ fun xy rm => ?_
  let y : Y := xy 1
  change xor (xor (rm.2 (rm.1 y)) (f (xy 0, rm.1.symm (rm.1 y)))) (rm.2 (rm.1 y)) = f (xy 0, y)
  rw [Equiv.symm_apply_apply]
  cases rm.2 (rm.1 y) <;> cases f (xy 0, y) <;> rfl

/-- Explicit simulator for `fknTruthTablePSM`: draws uniform `(z, T) ∈ Y × (Y → Bool)` and
outputs `(T, (z, T z ⊕ out))`. -/
@[expose] noncomputable def fknTruthTableSim.{u} (Y : Type u) [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (out : Bool) :
    PMF (∀ i : Fin 2, psmPairType (Y → Bool) (Y × Bool) i) :=
  (PMF.uniformOfFintype (Y × (Y → Bool))).map
    (fun zT => psmPair zT.2 (zT.1, xor (zT.2 zT.1) out))

private theorem fknTruthTable_evalPerm_uniform {Y : Type*} [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (y : Y) :
    (PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))).map (fun p => (p.1 y, p.2)) =
      PMF.uniformOfFintype (Y × (Y → Bool)) := by
  have hperm :
      (PMF.uniformOfFintype (Equiv.Perm Y)).map (fun π : Equiv.Perm Y => π y) =
        PMF.uniformOfFintype Y :=
    uniformOfFintype_map_eq_uniformOfFinset_of_equiv (fun π : Equiv.Perm Y => π y)
      Finset.univ Finset.univ_nonempty (fun _ => Finset.mem_univ _) fun z₁ _ z₂ _ =>
        ⟨Equiv.mulLeft (Equiv.swap z₁ z₂), fun π => by simp [Equiv.swap_apply_eq_iff]⟩
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.map_bind,
    ← hperm, PMF.bind_map]
  congr 1
  funext π
  simp only [PMF.map_comp, Function.comp_def]

/-- `fknTruthTablePSM` is perfectly private for any `f : X × Y → Bool` with nonempty `Y`. -/
theorem fknTruthTablePSM_private.{u} {X Y : Type u} [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (f : X × Y → Bool) :
    (fknTruthTablePSM f).IsPerfectlyPrivate (fun xy => f (xy 0, xy 1)) := by
  refine ⟨fknTruthTableSim Y, fun xy => ?_⟩
  let x : X := xy 0
  let y : Y := xy 1
  let e : Equiv.Perm Y × (Y → Bool) ≃ Equiv.Perm Y × (Y → Bool) :=
    { toFun := fun rm => (rm.1, fun z => xor (rm.2 z) (f (x, rm.1.symm z)))
      invFun := fun rm => (rm.1, fun z => xor (rm.2 z) (f (x, rm.1.symm z)))
      left_inv := fun ⟨π, mask⟩ => Prod.ext rfl (funext fun z => by
        dsimp only
        cases mask z <;> cases f (x, π.symm z) <;> rfl)
      right_inv := fun ⟨π, mask⟩ => Prod.ext rfl (funext fun z => by
        dsimp only
        cases mask z <;> cases f (x, π.symm z) <;> rfl) }
  have hcomp : (fknTruthTablePSM f).msg xy =
      (fun zT : Y × (Y → Bool) => psmPair zT.2 (zT.1, xor (zT.2 zT.1) (f (x, y)))) ∘
        (fun rm : Equiv.Perm Y × (Y → Bool) => (rm.1 y, rm.2)) ∘ e := by
    funext ⟨π, mask⟩ ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ =>
      change (π y, mask (π y)) =
        (π y, xor (xor (mask (π y)) (f (x, π.symm (π y)))) (f (x, y)))
      rw [Equiv.symm_apply_apply]
      congr 1
      cases mask (π y) <;> cases f (x, y) <;> rfl
  have hrel :
      (PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))).map
          ((fun rm : Equiv.Perm Y × (Y → Bool) => (rm.1 y, rm.2)) ∘ e) =
        (PMF.uniformOfFintype (Equiv.Perm Y × (Y → Bool))).map
          (fun rm => (rm.1 y, rm.2)) := by
    relabel_uniform e with rm
  rw [PSMScheme.msgDist, hcomp]
  dsimp only [fknTruthTablePSM]
  rw [← PMF.map_comp, hrel, fknTruthTable_evalPerm_uniform y]
  rfl

/-- Exact message-space cardinalities of `fknTruthTablePSM`: Alice sends one of `2 ^ |Y|` bit
vectors and Bob sends one of `2 * |Y|` pairs `(index, mask bit)`. -/
theorem fknTruthTablePSM_comm_card (Y : Type*) [Fintype Y] [DecidableEq Y] :
    Fintype.card (Y → Bool) = 2 ^ Fintype.card Y ∧
      Fintype.card (Y × Bool) = 2 * Fintype.card Y := by
  simp [Fintype.card_prod, mul_comm]

/-- Exact bit-complexity bound of `fknTruthTablePSM` (`Nonempty Y`): Alice transmits `|Y|` bits
and Bob transmits `⌈log₂ |Y|⌉ + 1` bits. -/
theorem fknTruthTablePSM_comm_bits (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    Nat.clog 2 (Fintype.card (Y → Bool)) = Fintype.card Y ∧
      Nat.clog 2 (Fintype.card (Y × Bool)) = Nat.clog 2 (Fintype.card Y) + 1 := by
  rw [(fknTruthTablePSM_comm_card Y).1, (fknTruthTablePSM_comm_card Y).2]
  refine ⟨Nat.clog_pow 2 (Fintype.card Y) (by decide), ?_⟩
  have hn : 1 ≤ Fintype.card Y := Fintype.card_pos
  rw [Nat.clog_of_one_lt (by decide) (by omega),
    show (2 * Fintype.card Y + 2 - 1) / 2 = Fintype.card Y by omega]

end FKN94

/-! ### 3. Kilian / IK '97 Monoid-Program PSM and Barrington `NC¹` Corollary -/

section KilianIK97

/-- Boundary blinding element `r_{m-1}` for `0 < m < L`, and `1` at endpoints `m = 0` and
`m = L`. -/
@[expose] def kilianBoundary {G : Type*} [One G] {L : ℕ} (r : Fin (L - 1) → G) (m : ℕ) : G :=
  if _ : 0 < m ∧ m < L then r ⟨m - 1, by omega⟩ else 1

/-- Kilian-randomized instruction tuple: entry `j` is `r_{j-1}⁻¹ * a j * r_j`. -/
@[expose] def kilianStep {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) (j : Fin L) : G :=
  (kilianBoundary r j.val)⁻¹ * a j * kilianBoundary r (j.val + 1)

/-- Ordered product of the first `m` entries of `v : Fin L → G`. -/
@[expose] def kilianPrefixProd {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) (m : ℕ)
    (hm : m ≤ L) : G :=
  (List.ofFn (fun i : Fin m => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩)).prod

private theorem kilianPrefixProd_succ {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G) {m : ℕ}
    (hm : m + 1 ≤ L) :
    kilianPrefixProd v (m + 1) hm =
      kilianPrefixProd v m (Nat.le_of_succ_le hm) * v ⟨m, hm⟩ := by
  simp only [kilianPrefixProd, List.ofFn_succ', List.prod_concat]
  rfl

private theorem kilianPrefixProd_step {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) : ∀ (m : ℕ) (hm : m ≤ L),
      kilianPrefixProd (kilianStep a r) m hm = kilianPrefixProd a m hm * kilianBoundary r m
  | 0, _ => by simp [kilianPrefixProd, kilianBoundary]
  | m + 1, hm => by
    rw [kilianPrefixProd_succ, kilianPrefixProd_step a r m (Nat.le_of_succ_le hm),
      kilianPrefixProd_succ]
    simp only [kilianStep]
    group

/-- Full telescoping product: `∏ (kilianStep a r) = ∏ a`. -/
theorem kilianStep_prod {G : Type*} [Group G] {L : ℕ} (a : Fin L → G) (r : Fin (L - 1) → G) :
    (List.ofFn (kilianStep a r)).prod = (List.ofFn a).prod := by
  have h := kilianPrefixProd_step a r L le_rfl
  change kilianPrefixProd (kilianStep a r) L le_rfl = kilianPrefixProd a L le_rfl at *
  simpa [kilianBoundary] using h

/-- Fiber of length-`L` group tuples whose ordered product equals `target`. -/
abbrev KilianFiber (G : Type*) [Monoid G] (L : ℕ) (target : G) : Type _ :=
  {g : Fin L → G // (List.ofFn g).prod = target}

/-- For `L ≥ 1`, every target element `target : G` has a witness in `KilianFiber G L target`. -/
theorem kilianFiber_nonempty {G : Type*} [Monoid G] {L : ℕ} (hL : 1 ≤ L) (target : G) :
    Nonempty (KilianFiber G L target) := by
  let g : Fin L → G := fun j => if j.val = 0 then target else 1
  have hprod : ∀ (m : ℕ) (hm : m ≤ L), 1 ≤ m → kilianPrefixProd g m hm = target := by
    intro m hm h1
    induction m with
    | zero => omega
    | succ k ih =>
      rw [kilianPrefixProd_succ]
      rcases eq_or_ne k 0 with rfl | hk
      · simp [kilianPrefixProd, g]
      · rw [ih (Nat.le_of_succ_le hm) (Nat.pos_of_ne_zero hk)]
        simp [g, hk]
  exact ⟨⟨g, hprod L le_rfl hL⟩⟩

private theorem kilianPrefixProd_congr {G : Type*} [Monoid G] {L : ℕ} (v : Fin L → G)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (hm₁ : m₁ ≤ L) :
    kilianPrefixProd v m₁ hm₁ = kilianPrefixProd v m₂ (h ▸ hm₁) := by
  subst h
  rfl

private theorem kilianFiberEquiv_left_inv {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (r : Fin (L - 1) → G) :
    (fun g : KilianFiber G L (List.ofFn a).prod => fun t : Fin (L - 1) =>
      (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
        kilianPrefixProd g.val (t.val + 1) (by omega)) ⟨kilianStep a r, kilianStep_prod a r⟩ =
      r := by
  funext t
  dsimp only
  rw [kilianPrefixProd_step a r (t.val + 1) (by omega)]
  have hb : kilianBoundary r (t.val + 1) = r t := by
    have hcond : 0 < t.val + 1 ∧ t.val + 1 < L := ⟨Nat.succ_pos _, by omega⟩
    simp only [kilianBoundary, dite_eq_left_of_eq_true (eq_true hcond)]
    rfl
  rw [hb]
  group

private theorem kilianFiberEquiv_right_inv {G : Type*} [Group G] {L : ℕ} (a : Fin L → G)
    (g : KilianFiber G L (List.ofFn a).prod) :
    (⟨kilianStep a fun t =>
        (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
          kilianPrefixProd g.val (t.val + 1) (by omega),
      kilianStep_prod a _⟩ : KilianFiber G L (List.ofFn a).prod) = g := by
  apply Subtype.ext
  funext j
  let r : Fin (L - 1) → G := fun t =>
    (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
      kilianPrefixProd g.val (t.val + 1) (by omega)
  have hbd (m : ℕ) (hm : m ≤ L) :
      kilianBoundary r m = (kilianPrefixProd a m hm)⁻¹ * kilianPrefixProd g.val m hm := by
    by_cases h0 : m = 0
    · subst h0; simp [kilianBoundary, kilianPrefixProd]
    · by_cases hlt : m < L
      · have hpos : 0 < m := Nat.pos_of_ne_zero h0
        have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hpos
        simp only [kilianBoundary, hpos, hlt, and_self, ↓reduceDIte, r]
        rw [kilianPrefixProd_congr a hsub (by omega),
          kilianPrefixProd_congr g.val hsub (by omega)]
      · have heq : m = L := le_antisymm hm (Nat.not_lt.mp hlt)
        subst heq
        simp only [kilianBoundary, lt_irrefl, and_false, ↓reduceDIte]
        change 1 = (List.ofFn a).prod⁻¹ * (List.ofFn g.val).prod
        rw [g.property, inv_mul_cancel]
  change (kilianBoundary r j.val)⁻¹ * a j * kilianBoundary r (j.val + 1) = g.val j
  rw [hbd j.val (Nat.le_of_lt j.isLt), hbd (j.val + 1) j.isLt,
    kilianPrefixProd_succ a j.isLt, kilianPrefixProd_succ g.val j.isLt]
  group

/-- **Exact Kilian fiber bijection**: for any sequence `a : Fin L → G`, Kilian randomization
maps `Fin (L - 1) → G` bijectively onto the product fiber `{g | prod g = prod a}`. -/
def kilianFiberEquiv {G : Type*} [Group G] {L : ℕ} (a : Fin L → G) :
    (Fin (L - 1) → G) ≃ KilianFiber G L (List.ofFn a).prod where
  toFun r := ⟨kilianStep a r, kilianStep_prod a r⟩
  invFun g t :=
    (kilianPrefixProd a (t.val + 1) (by omega))⁻¹ *
      kilianPrefixProd g.val (t.val + 1) (by omega)
  left_inv := kilianFiberEquiv_left_inv a
  right_inv := kilianFiberEquiv_right_inv a

/-- Party `i`'s message type in `kilianMonoidPSM`: one group element for each instruction of `P`
reading party `i`'s coordinate. -/
abbrev KilianMsg (k : ℕ) {α G : Type*} (P : MonoidProgram (Fin k) α G) (i : Fin k) : Type _ :=
  {j : Fin P.toList.length // (P.toList[j]).var = i} → G

/-- Equivalence assembling all parties' messages in `kilianMonoidPSM` into the full length-`L`
group tuple. -/
@[expose] def kilianAssemble {k : ℕ} {α G : Type*} (P : MonoidProgram (Fin k) α G) :
    (∀ i : Fin k, KilianMsg k P i) ≃ (Fin P.toList.length → G) where
  toFun m j := m (P.toList[j]).var ⟨j, rfl⟩
  invFun g _ j := g j.val
  left_inv m := by
    funext i ⟨j, hj⟩
    subst hj
    rfl
  right_inv _ := rfl

/-- **Kilian / IK '97 Monoid-Program PSM**: given a `MonoidProgram` `P` over a finite group `G`
and target `σ : G`, parties share uniform `r : Fin (L - 1) → G`, party `I_j.var` sends
`r_{j-1}⁻¹ * I_j.eval x * r_j`, and the referee outputs `decide (∏ g_j = σ)`. -/
@[expose] noncomputable def kilianMonoidPSM {k : ℕ} {α G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (P : MonoidProgram (Fin k) α G) (σ : G) :
    PSMScheme (Fin k) (fun _ => α) (KilianMsg k P) (Fin (P.toList.length - 1) → G) Bool where
  randDist := PMF.uniformOfFintype (Fin (P.toList.length - 1) → G)
  enc _ xi r j :=
    (kilianBoundary r j.val.val)⁻¹ * (P.toList[j.val]).select xi *
      kilianBoundary r (j.val.val + 1)
  dec m := decide ((List.ofFn (kilianAssemble P m)).prod = σ)

private theorem kilianAssemble_msg {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (P : MonoidProgram (Fin k) α G) (σ : G) (x : Fin k → α)
    (r : Fin (P.toList.length - 1) → G) :
    kilianAssemble P ((kilianMonoidPSM P σ).msg x r) =
      kilianStep (fun j : Fin P.toList.length => (P.toList[j]).eval x) r :=
  rfl

private theorem kilian_ofFn_eval_prod {k : ℕ} {α G : Type*} [Monoid G]
    (P : MonoidProgram (Fin k) α G) (x : Fin k → α) :
    (List.ofFn (fun j : Fin P.toList.length => (P.toList[j]).eval x)).prod = P.eval x := by
  rw [MonoidProgram.eval_eq_prod]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- Exact correctness of `kilianMonoidPSM` for any program `σ`-computing `f` with `σ ≠ 1`. -/
theorem kilianMonoidPSM_correct {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hσ : σ ≠ 1) (hcomp : P.Computes σ f) :
    (kilianMonoidPSM P σ).IsCorrect f := by
  refine (kilianMonoidPSM P σ).isCorrect_of_forall f fun x r => ?_
  change decide ((List.ofFn (kilianAssemble P ((kilianMonoidPSM P σ).msg x r))).prod = σ) = f x
  rw [kilianAssemble_msg, kilianStep_prod, kilian_ofFn_eval_prod, hcomp x]
  cases f x <;> simp [hσ.symm]

/-- Explicit fiber-uniform simulator for `kilianMonoidPSM`: draws a uniformly random tuple in
`{g : Fin L → G | prod g = if b then σ else 1}` and dispatches entries to parties. -/
@[expose] noncomputable def kilianSim {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (P : MonoidProgram (Fin k) α G) (σ : G) (hL : 1 ≤ P.toList.length) (b : Bool) :
    PMF (∀ i : Fin k, KilianMsg k P i) :=
  haveI : Nonempty (KilianFiber G P.toList.length (if b then σ else 1)) :=
    kilianFiber_nonempty hL (if b then σ else 1)
  (PMF.uniformOfFintype (KilianFiber G P.toList.length (if b then σ else 1))).map
    (fun g => (kilianAssemble P).symm g.val)

/-- The message distribution of `kilianMonoidPSM` on input `x` equals the fiber-uniform simulator
evaluated at `f x`. -/
theorem kilianMonoidPSM_msgDist_eq_sim {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hL : 1 ≤ P.toList.length) (hcomp : P.Computes σ f) (x : Fin k → α) :
    (kilianMonoidPSM P σ).msgDist x = kilianSim P σ hL (f x) := by
  let a : Fin P.toList.length → G := fun j => (P.toList[j]).eval x
  have hprod : (List.ofFn a).prod = if f x then σ else 1 :=
    (kilian_ofFn_eval_prod P x).trans (hcomp x)
  have : Nonempty (KilianFiber G P.toList.length (if f x then σ else 1)) :=
    kilianFiber_nonempty hL _
  let eCast : KilianFiber G P.toList.length (List.ofFn a).prod ≃
      KilianFiber G P.toList.length (if f x then σ else 1) :=
    Equiv.subtypeEquivRight fun g => by rw [hprod]
  let e : (Fin (P.toList.length - 1) → G) ≃
      KilianFiber G P.toList.length (if f x then σ else 1) :=
    (kilianFiberEquiv a).trans eCast
  have hmsg : (kilianMonoidPSM P σ).msg x =
      (fun g : KilianFiber G P.toList.length (if f x then σ else 1) =>
        (kilianAssemble P).symm g.val) ∘ e := by
    funext r
    change (kilianMonoidPSM P σ).msg x r = (kilianAssemble P).symm (kilianStep a r)
    rw [← kilianAssemble_msg P σ x r, Equiv.symm_apply_apply]
  rw [PSMScheme.msgDist, hmsg]
  dsimp only [kilianMonoidPSM, kilianSim]
  relabel_uniform e with r

/-- Exact perfect privacy of `kilianMonoidPSM` for any program of length `≥ 1` computing `f`. -/
theorem kilianMonoidPSM_private {k : ℕ} {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hL : 1 ≤ P.toList.length) (hcomp : P.Computes σ f) :
    (kilianMonoidPSM P σ).IsPerfectlyPrivate f :=
  ⟨kilianSim P σ hL, kilianMonoidPSM_msgDist_eq_sim hL hcomp⟩

/-- Ranked DAG representation of a `MonoidProgram` over a finite monoid `G` with accepting state
`σ`, bridging `MonoidProgram` to `Cslib.BranchingPrograms.BranchingProgram`. -/
@[expose] def psmBranchingGraphOfMonoid {k : ℕ} {α G : Type*} [Monoid G] [DecidableEq G]
    (P : MonoidProgram (Fin k) α G) (σ : G) :
    BranchingProgram.Graph (Fin k) α (Fin (P.toList.length + 1) × G) where
  start := (⟨0, Nat.zero_lt_succ _⟩, 1)
  node v :=
    if h : v.1.val < P.toList.length then
      .branch (P.toList[v.1.val]).var fun a =>
        (⟨v.1.val + 1, Nat.succ_lt_succ h⟩, v.2 * (P.toList[v.1.val]).select a)
    else
      .sink (decide (v.2 = σ))
  rank v := P.toList.length - v.1.val
  rank_lt v i next a hstep := by
    by_cases h : v.1.val < P.toList.length
    · simp only [h, ↓reduceDIte] at hstep
      cases hstep
      dsimp only
      omega
    · simp only [h, ↓reduceDIte] at hstep
      cases hstep

/-- Deterministic layered branching program of size `(L + 1) * |G|` equivalent to `P`. -/
@[expose] noncomputable def psmBranchingProgramOfMonoid {k : ℕ} {α G : Type*} [Monoid G]
    [Fintype G] [DecidableEq G] (P : MonoidProgram (Fin k) α G) (σ : G) :
    BranchingProgram (Fin k) α :=
  (psmBranchingGraphOfMonoid P σ).toBranchingProgram

private theorem psmBranchingGraph_evalNode {k : ℕ} {α G : Type*} [Monoid G] [Fintype G]
    [DecidableEq G] (P : MonoidProgram (Fin k) α G) (σ : G) (x : Fin k → α) :
    ∀ (d : ℕ) (i : Fin (P.toList.length + 1)) (g : G),
      P.toList.length - i.val = d →
      (psmBranchingGraphOfMonoid P σ).evalNode x (i, g) =
        decide (g * ((P.toList.drop i.val).map (·.eval x)).prod = σ)
  | 0, i, g, hd => by
    have hge : ¬ i.val < P.toList.length := by omega
    have hdrop : P.toList.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [(psmBranchingGraphOfMonoid P σ).evalNode_sink x (b := decide (g = σ))
      (by simp [psmBranchingGraphOfMonoid, hge]), hdrop]
    simp
  | d + 1, i, g, hd => by
    have hlt : i.val < P.toList.length := by omega
    have hbr := (psmBranchingGraphOfMonoid P σ).evalNode_branch x
      (v := (i, g)) (i := (P.toList[i.val]).var)
      (next := fun a => (⟨i.val + 1, Nat.succ_lt_succ hlt⟩, g * (P.toList[i.val]).select a))
      (by simp [psmBranchingGraphOfMonoid, hlt])
    have hd' : P.toList.length - (⟨i.val + 1, Nat.succ_lt_succ hlt⟩ : Fin _).val = d := by
      dsimp only
      omega
    rw [hbr, psmBranchingGraph_evalNode P σ x d ⟨i.val + 1, Nat.succ_lt_succ hlt⟩
      (g * (P.toList[i.val]).select (x (P.toList[i.val]).var)) hd']
    rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.prod_cons, ← mul_assoc]
    rfl

/-- `psmBranchingProgramOfMonoid` computes `f` with size `(P.toList.length + 1) * Fintype.card G`
whenever `P` `σ`-computes `f` (`σ ≠ 1`). -/
theorem psmBranchingProgramOfMonoid_spec {k : ℕ} {α G : Type*} [Monoid G] [Fintype G]
    [DecidableEq G] {P : MonoidProgram (Fin k) α G} {σ : G} {f : (Fin k → α) → Bool}
    (hσ : σ ≠ 1) (hcomp : P.Computes σ f) :
    (∀ x, (psmBranchingProgramOfMonoid P σ).eval x = f x) ∧
      (psmBranchingProgramOfMonoid P σ).size = (P.toList.length + 1) * Fintype.card G := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [psmBranchingProgramOfMonoid, BranchingProgram.Graph.eval_toBranchingProgram]
    change (psmBranchingGraphOfMonoid P σ).evalNode x (⟨0, Nat.zero_lt_succ _⟩, 1) = f x
    rw [psmBranchingGraph_evalNode P σ x P.toList.length ⟨0, Nat.zero_lt_succ _⟩ 1 (by simp)]
    simp only [List.drop_zero, one_mul, ← MonoidProgram.eval_eq_prod, hcomp x]
    cases f x <;> simp [hσ.symm]
  · simp [psmBranchingProgramOfMonoid, Fintype.card_prod]

/-- **Barrington `S₅` NOT & AND composition for Kilian PSM**: composing `MonoidProgram.Computes.not`
and `MonoidProgram.Computes.and` over `Equiv.Perm (Fin 5)` yields correct and perfectly private
Kilian PSM schemes for negation and conjunction with 5-cycle outputs ([Barrington1989],
[IshaiKushilevitz1997]). -/
theorem barrington_and_not_psm {k : ℕ} [NeZero k] {α : Type*}
    {P Q : MonoidProgram (Fin k) α (Equiv.Perm (Fin 5))}
    {σ τ : Equiv.Perm (Fin 5)} {f g : (Fin k → α) → Bool}
    (hσ : Equiv.Perm.IsFiveCycle σ) (hcomm : Equiv.Perm.IsFiveCycle (σ * τ * σ⁻¹ * τ⁻¹))
    (hP : P.Computes σ f) (hQ : Q.Computes τ g) (hL : 1 ≤ P.toList.length) :
    let Pnot := MonoidProgram.mulLeft σ P.inv
    let Pand := P * Q * P.inv * Q.inv
    ((kilianMonoidPSM Pnot σ).IsCorrect (fun x => !f x) ∧
      (kilianMonoidPSM Pnot σ).IsPerfectlyPrivate (fun x => !f x)) ∧
    ((kilianMonoidPSM Pand (σ * τ * σ⁻¹ * τ⁻¹)).IsCorrect (fun x => f x && g x) ∧
      (kilianMonoidPSM Pand (σ * τ * σ⁻¹ * τ⁻¹)).IsPerfectlyPrivate (fun x => f x && g x)) := by
  have hPinv : P.inv.Computes σ⁻¹ f := fun x => by
    rw [MonoidProgram.eval_inv, hP x]
    cases f x <;> simp
  have hnotComp : (MonoidProgram.mulLeft σ P.inv).Computes σ (fun x => !f x) :=
    MonoidProgram.Computes.not hPinv
  have hnotLen : 1 ≤ (MonoidProgram.mulLeft σ P.inv).toList.length := by
    rw [MonoidProgram.length_mulLeft]
    exact le_max_left 1 _
  have handComp : (P * Q * P.inv * Q.inv).Computes (σ * τ * σ⁻¹ * τ⁻¹) (fun x => f x && g x) :=
    MonoidProgram.Computes.and hP hQ
  have handLen : 1 ≤ (P * Q * P.inv * Q.inv).toList.length := by
    simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_inv]
    omega
  exact ⟨⟨kilianMonoidPSM_correct hσ.ne_one hnotComp,
      kilianMonoidPSM_private hnotLen hnotComp⟩,
    ⟨kilianMonoidPSM_correct hcomm.ne_one handComp,
      kilianMonoidPSM_private handLen handComp⟩⟩

/-- **Barrington–IK '97 `NC¹` PSM Theorem**: every language `L ∈ NC 1` admits a polynomially
bounded function `s : ℕ → ℕ` such that for every input length `n ≥ 1`, there is a permutation
branching program `P` over `Equiv.Perm (Fin 5)` of length `1 ≤ L_P ≤ s n` whose `kilianMonoidPSM`
is exactly correct and perfectly private for `L.slice n` ([Barrington1989],
[IshaiKushilevitz1997]). -/
theorem barrington_nc1_psm {L : Language Bool} (hL : L ∈ NC 1) :
    ∃ s : ℕ → ℕ, Cslib.PolynomiallyBounded s ∧
      ∀ (n : ℕ) [NeZero n],
        ∃ (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin 5))) (σ : Equiv.Perm (Fin 5)),
          1 ≤ P.toList.length ∧ P.toList.length ≤ s n ∧
          (kilianMonoidPSM P σ).IsCorrect (L.slice n) ∧
          (kilianMonoidPSM P σ).IsPerfectlyPrivate (L.slice n) := by
  obtain ⟨s, hs, hbar⟩ := exists_monoidProgram_computes_of_mem_NC_one hL
  let σ : Equiv.Perm (Fin 5) := List.formPerm ([0, 1, 2, 3, 4] : List (Fin 5))
  have hσ : Equiv.Perm.IsFiveCycle σ := Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  refine ⟨fun n => s n + 1, hs.add (Cslib.PolynomiallyBounded.const 1), fun n _ => ?_⟩
  obtain ⟨P, hPlen, hPcomp⟩ := hbar n σ hσ
  let P' := MonoidProgram.mulLeft 1 P
  have hP'len1 : 1 ≤ P'.toList.length := by
    rw [MonoidProgram.length_mulLeft]
    exact le_max_left 1 _
  have hP'len2 : P'.toList.length ≤ s n + 1 := by
    rw [MonoidProgram.length_mulLeft]
    exact max_le (Nat.le_add_left 1 _) (hPlen.trans (Nat.le_succ _))
  have hP'comp : P'.Computes σ (L.slice n) := fun x => by
    simpa [P', MonoidProgram.eval_mulLeft] using hPcomp x
  exact ⟨P', σ, hP'len1, hP'len2, kilianMonoidPSM_correct hσ.ne_one hP'comp,
    kilianMonoidPSM_private hP'len1 hP'comp⟩

end KilianIK97

end Cslib.Crypto.Protocols.MPC
