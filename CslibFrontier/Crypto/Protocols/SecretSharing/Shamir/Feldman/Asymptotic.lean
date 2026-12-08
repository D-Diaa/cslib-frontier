/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Data.List.GetD

/-!
# Feldman VSS: computable strict-PPT view simulator and asymptotic DL reduction

This module complements the algebraic completeness and polynomial-soundness core in
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman` with a word-level, uniform strict
probabilistic polynomial-time (`IsPPTOn`) view simulator and computational secrecy (one-wayness)
reduction to `PrimeOrderGroupFamily.DiscreteLog setup`, formalizing Feldman's discrete-logarithm
argument that a Feldman dealing reveals nothing about the secret beyond `s • g` (see
[BonehShoup2023], Section 10.5 for the discrete-logarithm assumption and Lemma 22.1 /
Corollary 22.2, pp. 928–929 for interpolation in the exponent).

## Simulation strategy

For a coalition with nodes `xs` (`|xs| ≤ t`, all nonzero modulo the group order `q`) let
`L(X) = ∏_{x ∈ xs} (X - x)` and `L̂ = L(0)⁻¹ · L`, so `L̂(0) = 1`, `L̂(x) = 0` on `xs`, and
`deg L̂ ≤ t`. For a uniform blinding polynomial `K` with `K(0) = 0`, the polynomial
`f = s · L̂ + K` is a uniformly random degree-`≤ t` sharing polynomial of `s` (a translation of the
tail coefficients), its coefficient commitments are `C_0 = s • g` and
`C_j = ℓ̂_j • (s • g) + k_j • g`,
and the coalition's shares are `f(x) = K(x)`. Hence the whole view is computable from `s • g` and
`K` alone. A strict PPT machine samples `K` with `n + t + q.size` fair bits per coefficient
(`ProbComp.sampleModNat`), which costs total-variation distance at most `2⁻ⁿ`.

## Main definitions

- `WordView`, `encWordView`, `encAdvInput`, `encSimInput`: word-level views and encodings.
- `realWordView`, `realWordViewDist`: the real word-level Feldman view of a coalition.
- `simViewWord`: the uniform strict-PPT view simulator.
- `secretRecoveryGame`, `recoveryToDLWord`: the asymptotic secret-recovery game and the
  discrete-logarithm adversary built from a secret-recovery adversary.

## Main results

- `realWordView_eq_commit_share`, `coalition_valid_of_params`: bridge from typed `Feldman.commit`
  and `Shamir.share` to `realWordView`.
- `isPPTOn_simViewWord`, `closeTo_realWordViewDist_simViewWord`: the simulator is uniformly
  strict PPT and `2⁻ⁿ`-close to the real view, given only `(n, d, s • g)`.
- `isPPTOn_recoveryToDLWord`, `succProbability_secretRecoveryGame_le`,
  `negligible_secretRecoveryGame_of_discreteLog`: under `PrimeOrderGroupFamily.DiscreteLog setup`,
  every uniform strict-PPT adversary recovers the secret with negligible probability.

## Scope and modeling boundaries

- Threshold and coalition are polynomial-time functions of the public group parameters; the
  coalition nodes must be nonzero modulo `q` (otherwise a share is the secret itself) and number
  at most the threshold. Distinctness of nodes is not needed for the reduction.
- Secrecy is stated as secret recovery (one-wayness) for a uniformly random secret, which is the
  security notion Feldman's discrete-logarithm argument delivers; Feldman VSS is not semantically
  secure, since `s • g` is public.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (the discrete-logarithm assumption) and Lemma 22.1 / Corollary 22.2 (pp. 928–929,
  interpolation in the exponent).
* P. Feldman, *A Practical Scheme for Non-interactive Verifiable Secret Sharing*,
  28th Annual Symposium on Foundations of Computer Science (SFCS 1987), IEEE, pp. 427–438,
  doi:10.1109/sfcs.1987.4.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Coefficient-list arithmetic modulo `q` -/

/-- Multiply the coefficient list `p` (constant coefficient first) by `X - x`, reducing every
coefficient modulo `q`. -/
private def mulLinearNat (q x : ℕ) (p : List ℕ) : List ℕ :=
  ((0 :: p).zip (p ++ [0])).map fun uv => (uv.1 + (q - x % q) * uv.2) % q

/-- Coefficients (constant coefficient first, reduced modulo `q`) of the vanishing polynomial
`∏_{x ∈ xs} (X - x)` of the node list `xs`. -/
private def vanishingCoeffsNat (q : ℕ) (xs : List ℕ) : List ℕ :=
  xs.foldl (fun p x => mulLinearNat q x p) [1 % q]

/-- Horner evaluation modulo `q` of the coefficient list `l` (constant coefficient first) at
`x`. -/
private def hornerModNat (q x : ℕ) (l : List ℕ) : ℕ :=
  l.reverse.foldl (fun acc c => (c + x * acc) % q) 0

section Semantics

variable {q : ℕ}

private theorem ofCoeffList_map_zip_aux (b : ℕ) (a : ℕ) (p : List ℕ) :
    Polynomial.ofCoeffList
        ((((a :: p).zip (p ++ [0])).map fun uv => (uv.1 + b * uv.2) % q).map
          (Nat.cast : ℕ → ZMod q)) =
      Polynomial.C (a : ZMod q) +
        (Polynomial.X + Polynomial.C (b : ZMod q)) *
          Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
  induction p generalizing a with
  | nil =>
    simp [Polynomial.ofCoeffList_cons]
  | cons c p ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.map_cons, Polynomial.ofCoeffList_cons]
    rw [ih c]
    push_cast [ZMod.natCast_mod]
    simp only [map_add, map_mul]
    ring

/-- `mulLinearNat q x p` represents `(X - x) * p` modulo `q`. -/
private theorem ofCoeffList_mulLinearNat [NeZero q] (x : ℕ) (p : List ℕ) :
    Polynomial.ofCoeffList ((mulLinearNat q x p).map (Nat.cast : ℕ → ZMod q)) =
      (Polynomial.X - Polynomial.C (x : ZMod q)) *
        Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
  rw [mulLinearNat, ofCoeffList_map_zip_aux]
  have hb : (((q - x % q : ℕ)) : ZMod q) = -(x : ZMod q) := by
    rw [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos q)).le, ZMod.natCast_self, ZMod.natCast_mod,
      zero_sub]
  rw [hb, map_neg, ← sub_eq_add_neg]
  simp

/-- `vanishingCoeffsNat q xs` represents the vanishing polynomial `∏_{x ∈ xs} (X - x)`
modulo `q`. -/
private theorem ofCoeffList_vanishingCoeffsNat [NeZero q] (xs : List ℕ) :
    Polynomial.ofCoeffList ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q)) =
      (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod := by
  have key : ∀ (ys : List ℕ) (p : List ℕ),
      Polynomial.ofCoeffList
          ((ys.foldl (fun p x => mulLinearNat q x p) p).map (Nat.cast : ℕ → ZMod q)) =
        (ys.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod *
          Polynomial.ofCoeffList (p.map (Nat.cast : ℕ → ZMod q)) := by
    intro ys
    induction ys with
    | nil => intro p; simp
    | cons y ys ih =>
      intro p
      rw [List.foldl_cons, ih, ofCoeffList_mulLinearNat, List.map_cons, List.prod_cons]
      ring
  rw [vanishingCoeffsNat, key]
  simp [Polynomial.ofCoeffList_cons, ZMod.natCast_mod]

private theorem length_mulLinearNat (q x : ℕ) (p : List ℕ) :
    (mulLinearNat q x p).length = p.length + 1 := by
  simp [mulLinearNat]

private theorem length_vanishingCoeffsNat (q : ℕ) (xs : List ℕ) :
    (vanishingCoeffsNat q xs).length = xs.length + 1 := by
  have key : ∀ (ys p : List ℕ),
      (ys.foldl (fun p x => mulLinearNat q x p) p).length = p.length + ys.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih => intro p; rw [List.foldl_cons, ih, length_mulLinearNat]; simp; omega
  rw [vanishingCoeffsNat, key]
  simp [Nat.add_comm]

private theorem lt_of_mem_mulLinearNat {q x a : ℕ} (hq : 0 < q) {p : List ℕ}
    (ha : a ∈ mulLinearNat q x p) : a < q := by
  simp only [mulLinearNat, List.mem_map] at ha
  obtain ⟨uv, -, rfl⟩ := ha
  exact Nat.mod_lt _ hq

/-- `hornerModNat q x l` is the evaluation at `x` of the polynomial with coefficient list `l`,
modulo `q`. -/
private theorem hornerModNat_cast (x : ℕ) (l : List ℕ) :
    (hornerModNat q x l : ZMod q) =
      (Polynomial.ofCoeffList (l.map (Nat.cast : ℕ → ZMod q))).eval (x : ZMod q) := by
  rw [Polynomial.eval_ofCoeffList, hornerModNat, List.foldl_reverse]
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons, List.map_cons, Polynomial.evalCoeffList_cons, ← ih,
      ZMod.natCast_mod]
    push_cast
    ring

end Semantics

/-! ### Polynomial-time certificates for the coefficient-list arithmetic -/

section Computability

/-- One multiplication by a linear factor is polynomial-time. -/
private theorem computableInPolyTime_mulLinearNat :
    ComputableInPolyTime (fun a : (ℕ × List ℕ) × ℕ => mulLinearNat a.1.1 a.2 a.1.2)
      (encProd (encProd encNat (encList encNat)) encNat) (encList encNat) := by
  unfold mulLinearNat
  refine ComputableInPolyTime.mapWith (encP := encProd encNat encNat)
    (encA := encProd encNat encNat)
    (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.1 + (p.1.1 - p.1.2 % p.1.1) * p.2.2) % p.1.1)
    (par := fun a : (ℕ × List ℕ) × ℕ => (a.1.1, a.2))
    (list := fun a : (ℕ × List ℕ) × ℕ => (0 :: a.1.2).zip (a.1.2 ++ [0])) ?_ ?_ ?_
  · refine .binary_mod' ?_ (by polytime)
    refine .binary_add' (by polytime) (.binary_mul' (.binary_sub' (by polytime)
      (.binary_mod' (by polytime) (by polytime))) (by polytime))
  · polytime
  · polytime

private theorem length_encList_le_of_forall_lt {q : ℕ} (l : List ℕ) (hl : ∀ c ∈ l, c < q) :
    (encList encNat l).length ≤ l.length * (2 * (encNat q).length + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := Nat.size_le_size (hl c (by simp)).le
    have ih' := ih fun c' hc' => hl c' (by simp [hc'])
    simp only [encNat_apply, Nat.size_eq_bits_len, List.map_cons, List.sum_cons,
      List.length_cons] at hc ih' ⊢
    nlinarith

/-- The coefficients of the vanishing polynomial of a computed node list modulo a computed
positive modulus are computable in polynomial time. -/
private theorem computableInPolyTime_vanishingCoeffsNat {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {xs : α → List ℕ} (hpos : ∀ a, 0 < q a)
    (hq : ComputableInPolyTime q input encNat)
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun a => vanishingCoeffsNat (q a) (xs a)) input (encList encNat) := by
  unfold vanishingCoeffsNat
  have h1 : ComputableInPolyTime (fun a => 1 % q a) input encNat :=
    (ComputableInPolyTime.const 1).binary_mod' hq
  have hinit : ComputableInPolyTime (fun a => [1 % q a]) input (encList encNat) := by
    polytime
  refine (ComputableInPolyTime.foldlWith_spec (step := fun q p x => mulLinearNat q x p)
    hq hxs hinit computableInPolyTime_mulLinearNat
    (fun a consumed state => state.length = consumed.length + 1 ∧ ∀ c ∈ state, c < q a)
    ?_ ?_
    (size := fun a => ((encList encNat (xs a)).length + 1) * (2 * (encNat (q a)).length + 1))
    ?_ ?_).1
  · intro a
    exact ⟨rfl, by simpa using Nat.mod_lt 1 (hpos a)⟩
  · intro a consumed state value _ ⟨hlen, _⟩
    refine ⟨?_, fun c hc => lt_of_mem_mulLinearNat (hpos a) hc⟩
    simp [length_mulLinearNat, hlen]
  · growth_poly [hxs.polyBounded_length, hq.polyBounded_length]
  · intro a consumed state hpre ⟨hlen, hlt⟩
    refine (length_encList_le_of_forall_lt state hlt).trans (Nat.mul_le_mul_right _ ?_)
    have h₁ := hpre.length_le
    have h₂ := length_le_length_encList encNat (xs a)
    omega

/-- Horner evaluation modulo a computed positive modulus is computable in polynomial time. -/
private theorem computableInPolyTime_hornerModNat {α : Type} {input : α ↪ List Bool}
    {q x : α → ℕ} {l : α → List ℕ} (hpos : ∀ a, 0 < q a)
    (hq : ComputableInPolyTime q input encNat) (hx : ComputableInPolyTime x input encNat)
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun a => hornerModNat (q a) (x a) (l a)) input encNat := by
  unfold hornerModNat
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encNat)
    (encL := encList encNat) (encB := encNat) (encP := encProd encNat encNat)
    (par := fun a => (q a, x a)) (list := fun a => (l a).reverse) (init := fun _ => 0)
    (step := fun p acc c => (c + p.2 * acc) % p.1) (by polytime) (by polytime) (.const 0)
    (.binary_mod' (.binary_add' (by polytime) (.binary_mul' (by polytime) (by polytime)))
      (by polytime)) (growth := fun a => (encNat (q a)).length) hq.polyBounded_length ?_
  · intro a state c _
    have hlt := Nat.mod_lt (c + x a * state) (hpos a)
    have h := (Nat.size_le_size hlt.le).trans (Nat.le_add_left (q a).size state.size)
    simpa only [encNat_apply, Nat.size_eq_bits_len] using h

end Computability

/-! ### Word-level Feldman views and the view simulator -/

section WordViews

/-- A word-level Feldman view: the encoded commitment vector `[C_0, …, C_t]` together with the
coalition's `(node, share)` pairs. -/
abbrev WordView := List (List Bool) × List (ℕ × ℕ)

/-- Canonical binary encoding of a `WordView`. -/
abbrev encWordView : WordView ↪ List Bool :=
  encProd (encList encBits) (encList (encProd encNat encNat))

/-- Encoding of a secret-recovery adversary's input `(n, d, view)`. -/
abbrev encAdvInput (F : PrimeOrderGroupFamily) : ℕ × F.Desc × WordView ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encWordView)

/-- Encoding of the simulator's input `(n, d, S)` with `S` the encoded group element `s • g`. -/
abbrev encSimInput (F : PrimeOrderGroupFamily) : ℕ × F.Desc × List Bool ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Coefficients `ℓ̂_0, …, ℓ̂_t` (reduced modulo `q`) of the normalized vanishing polynomial
`L̂(X) = L(0)⁻¹ · ∏_{x ∈ xs} (X - x)`, zero-padded or truncated to length `t + 1`. The inverse of
`L(0)` is computed by `PrimeOrderGroupFamily.extractNat`. -/
private def normVanishingCoeffsNat (q t : ℕ) (xs : List ℕ) : List ℕ :=
  ((vanishingCoeffsNat q xs ++ List.replicate t 0).take (t + 1)).map fun a =>
    PrimeOrderGroupFamily.extractNat q ((vanishingCoeffsNat q xs).headD 0) a 0 0

variable (F : PrimeOrderGroupFamily)

/-- The real word-level Feldman view of the coalition with nodes `xs` for secret `s` and tail
coefficients `r`: commitments `C_j = c_j • g` to the coefficients `c = (s, r_0, …, r_{t-1})` and
shares `f(x) = ∑_j c_j x^j` (as canonical residues). -/
@[expose] def realWordView (d : F.Desc) (t : ℕ) (xs : List ℕ) (s : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) : WordView :=
  (List.ofFn fun j : Fin (t + 1) =>
      F.encode d ((Fin.cons s r : Fin (t + 1) → ZMod (F.order d)) j • F.generator d),
    xs.map fun x => (x, (∑ j : Fin (t + 1),
      (Fin.cons s r : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ)).val))

/-- The real word-level Feldman view distribution under uniform tail coefficients. -/
@[expose] noncomputable def realWordViewDist (d : F.Desc) (t : ℕ) (xs : List ℕ)
    (s : ZMod (F.order d)) : PMF WordView :=
  (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map (realWordView F d t xs s)

/-- Deterministic part of the simulator: from the encoded secret commitment `Sw` and blinding
residues `ks = (k_1, …, k_t)`, output `C_0 = Sw`, `C_j = ℓ̂_j • Sw + k_j • g`, and the shares
`K(x)` of `K(X) = ∑_j k_j X^j`. -/
private def simWordViewOf (d : F.Desc) (t : ℕ) (xs : List ℕ) (Sw : List Bool) (ks : List ℕ) :
    WordView :=
  (Sw :: ((normVanishingCoeffsNat (F.order d) t xs).tail.zip ks).map (fun p =>
      F.add (d, F.smul (d, p.1, Sw), F.smul (d, p.2, F.encode d (F.generator d)))),
    xs.map fun x => (x, hornerModNat (F.order d) x (0 :: ks)))

/-- The computable uniform strict-PPT Feldman view simulator: on `(n, d, Sw)` sample `t` residues
with `n + t + q.size` fair bits each and run `simWordViewOf`. -/
noncomputable def simViewWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ) (n : ℕ)
    (d : F.Desc) (Sw : List Bool) : ProbComp WordView :=
  simWordViewOf F d (threshold d) (coalition d) Sw <$>
    OracleComp.replicate (threshold d)
      (ProbComp.sampleModNat (n + threshold d + (F.order d).size) (F.order d))

/-- Word-level asymptotic Feldman secret-recovery game: draw `d ← setup n` and a uniform secret
`s`, give the adversary `(n, d)` and the real view of the coalition `coalition d` under threshold
`threshold d`, and accept iff its output, read as a binary number modulo `q`, is `s`. -/
@[expose] noncomputable def secretRecoveryGame (setup : ℕ → PMF F.Desc) (threshold : F.Desc → ℕ)
    (coalition : F.Desc → List ℕ) (A : ℕ → F.Desc × WordView → ProbComp (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let s ← PMF.uniformOfFintype (ZMod (F.order d))
  let view ← realWordViewDist F d (threshold d) (coalition d) s
  let out ← ProbComp.eval (A n (d, view))
  return decide ((ofBits out : ZMod (F.order d)) = s)

/-- Discrete-logarithm adversary from a Feldman secret-recovery adversary: simulate the view from
the challenge `S = α • g` and forward `A`'s answer unchanged. -/
@[expose] noncomputable def recoveryToDLWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (A : ℕ → F.Desc × WordView → ProbComp (List Bool)) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) := do
  let view ← simViewWord F threshold coalition n input.1 input.2
  A n (input.1, view)

end WordViews

/-! ### Exactness of the simulator under ideal uniform residues -/

section ViewSemantics

private theorem getD_cast_eq {q : ℕ} (l : List ℕ) (j : ℕ) :
    ((l.getD j 0 : ℕ) : ZMod q) = (l.map (Nat.cast : ℕ → ZMod q)).getD j 0 := by
  have h := List.getD_map (l := l) (n := j) (d := 0) (Nat.cast : ℕ → ZMod q)
  rw [Nat.cast_zero] at h
  exact h.symm

/-- The coefficients computed by `vanishingCoeffsNat` are those of `∏_{x ∈ xs} (X - x)`. -/
private theorem vanishingCoeffsNat_getD_cast {q : ℕ} [NeZero q] (xs : List ℕ) (j : ℕ) :
    (((vanishingCoeffsNat q xs).getD j 0 : ℕ) : ZMod q) =
      (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.coeff j := by
  rw [getD_cast_eq, ← ofCoeffList_vanishingCoeffsNat, Polynomial.coeff_ofCoeffList]

private theorem natDegree_vanishing_le {q : ℕ} [NeZero q] (xs : List ℕ) :
    (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.natDegree ≤
      xs.length := by
  rw [← ofCoeffList_vanishingCoeffsNat]
  have h := Polynomial.natDegree_ofCoeffList_le
    ((vanishingCoeffsNat q xs).map (Nat.cast : ℕ → ZMod q))
  rw [List.length_map, length_vanishingCoeffsNat] at h
  omega

private theorem eval_vanishing_of_mem {q : ℕ} {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval (x : ZMod q) =
      0 := by
  rw [Polynomial.eval_list_prod]
  refine List.prod_eq_zero ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  exact ⟨x, hx, sub_self _⟩

private theorem eval_zero_vanishing_ne_zero {q : ℕ} [Fact q.Prime] {xs : List ℕ}
    (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) :
    (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval 0 ≠ 0 := by
  rw [Polynomial.eval_list_prod]
  refine List.prod_ne_zero ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, not_exists, not_and]
  intro x hx h
  exact hxs x hx (by simpa using h.symm)

private theorem length_normVanishingCoeffsNat (q t : ℕ) (xs : List ℕ) :
    (normVanishingCoeffsNat q t xs).length = t + 1 := by
  simp only [normVanishingCoeffsNat, List.length_map, List.length_take, List.length_append,
    length_vanishingCoeffsNat, List.length_replicate]
  omega

private theorem getD_map_take_append_replicate (f : ℕ → ℕ) (hf : f 0 = 0) (ℓ : List ℕ)
    {t j : ℕ} (hj : j < t + 1) :
    (((ℓ ++ List.replicate t 0).take (t + 1)).map f).getD j 0 = f (ℓ.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hj,
    ↓reduceIte]
  by_cases hjl : j < ℓ.length
  · simp [List.getElem?_append_left hjl, List.getElem?_eq_getElem hjl]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := ℓ) (by omega)]
    by_cases h' : j - ℓ.length < t
    · simp [h', hf]
    · simp [h', hf]

/-- Modulo a prime `q`, for nonzero nodes, the normalized coefficient `ℓ̂_j` is
`L(0)⁻¹ · L.coeff j` with `L = ∏_{x ∈ xs} (X - x)`. -/
private theorem normVanishingCoeffsNat_getD_cast {q : ℕ} [Fact q.Prime] {t : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) {j : ℕ} (hj : j < t + 1) :
    (((normVanishingCoeffsNat q t xs).getD j 0 : ℕ) : ZMod q) =
      ((xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval 0)⁻¹ *
        (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.coeff j := by
  have hq : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  set ℓ := vanishingCoeffsNat q xs with hℓ
  have hhead : ((ℓ.headD 0 : ℕ) : ZMod q) =
      (xs.map fun x : ℕ => Polynomial.X - Polynomial.C (x : ZMod q)).prod.eval 0 := by
    have : ℓ.headD 0 = ℓ.getD 0 0 := by cases ℓ <;> rfl
    rw [this, hℓ, vanishingCoeffsNat_getD_cast, Polynomial.coeff_zero_eq_eval_zero]
  have hc : ((ℓ.headD 0 : ℕ) : ZMod q) ≠ ((0 : ℕ) : ZMod q) := by
    rw [hhead, Nat.cast_zero]
    exact eval_zero_vanishing_ne_zero hxs
  have hf0 : PrimeOrderGroupFamily.extractNat q (ℓ.headD 0) 0 0 0 = 0 := by
    simp [PrimeOrderGroupFamily.extractNat]
  rw [normVanishingCoeffsNat, ← hℓ,
    getD_map_take_append_replicate (fun a => PrimeOrderGroupFamily.extractNat q (ℓ.headD 0) a 0 0)
      hf0 ℓ hj,
    PrimeOrderGroupFamily.extractNat_cast hc, hhead, Nat.cast_zero, sub_zero, sub_zero, hℓ,
    vanishingCoeffsNat_getD_cast]

/-- Horner evaluation of an explicit coefficient vector. -/
private theorem evalCoeffList_ofFn {R : Type*} [CommSemiring R] (z : R) :
    ∀ {m : ℕ} (f : Fin m → R),
      Polynomial.evalCoeffList z (List.ofFn f) = ∑ i, f i * z ^ (i : ℕ)
  | 0, f => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, Polynomial.evalCoeffList_cons, evalCoeffList_ofFn, Fin.sum_univ_succ,
      Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private theorem foldl_horner_lt {q x : ℕ} (hq : 0 < q) :
    ∀ (l : List ℕ) (acc : ℕ), acc < q → l.foldl (fun acc c => (c + x * acc) % q) acc < q
  | [], _, h => h
  | _ :: l, _, _ => foldl_horner_lt hq l _ (Nat.mod_lt _ hq)

private theorem hornerModNat_lt {q : ℕ} (hq : 0 < q) (x : ℕ) (l : List ℕ) :
    hornerModNat q x l < q :=
  foldl_horner_lt hq _ 0 hq

variable (F : PrimeOrderGroupFamily)

private theorem normVanishingCoeffsNat_eval_zero_of_mem {q : ℕ} [Fact q.Prime] {t : ℕ}
    {xs : List ℕ} (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod q) ≠ 0) {x : ℕ}
    (hx : x ∈ xs) :
    ∑ j : Fin (t + 1),
      (((normVanishingCoeffsNat q t xs).getD (j : ℕ) 0 : ℕ) : ZMod q) *
        (x : ZMod q) ^ (j : ℕ) = 0 := by
  set L := (xs.map fun y : ℕ => Polynomial.X - Polynomial.C (y : ZMod q)).prod with hL
  have hdeg : L.natDegree < t + 1 := lt_of_le_of_lt (natDegree_vanishing_le (q := q) xs) (by omega)
  have heval : ∑ j : Fin (t + 1), L.coeff j * (x : ZMod q) ^ (j : ℕ) = L.eval (x : ZMod q) := by
    rw [Polynomial.eval_eq_sum_range' hdeg (x : ZMod q),
      ← Fin.sum_univ_eq_sum_range (fun j => L.coeff j * (x : ZMod q) ^ j)]
  calc ∑ j : Fin (t + 1),
        (((normVanishingCoeffsNat q t xs).getD (j : ℕ) 0 : ℕ) : ZMod q) *
          (x : ZMod q) ^ (j : ℕ)
      = (L.eval 0)⁻¹ * ∑ j : Fin (t + 1), L.coeff j * (x : ZMod q) ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [normVanishingCoeffsNat_getD_cast hxs j.isLt, mul_assoc]
    _ = (L.eval 0)⁻¹ * L.eval (x : ZMod q) := by rw [heval]
    _ = 0 := by rw [hL, eval_vanishing_of_mem hx, mul_zero]

/-- Pointwise simulation identity: shifting the tail coefficients by `s • ℓ̂_tail`, the real
view for secret `s` coincides with the simulator's output computed only from `s • g`. -/
private theorem realWordView_shift_eq_simWordViewOf (d : F.Desc) {t : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod (F.order d)) ≠ 0)
    (s : ZMod (F.order d)) (k : Fin t → ZMod (F.order d)) :
    realWordView F d t xs s (fun i => s *
        (((normVanishingCoeffsNat (F.order d) t xs).getD ((i : ℕ) + 1) 0 : ℕ) :
          ZMod (F.order d)) + k i) =
      simWordViewOf F d t xs (F.encode d (s • F.generator d)) (List.ofFn fun i => (k i).val) := by
  set N := normVanishingCoeffsNat (F.order d) t xs with hN
  have hℓ0 : ((N.getD 0 0 : ℕ) : ZMod (F.order d)) = 1 := by
    rw [normVanishingCoeffsNat_getD_cast hxs (by omega), Polynomial.coeff_zero_eq_eval_zero,
      inv_mul_cancel₀ (eval_zero_vanishing_ne_zero hxs)]
  have hcoef : ∀ j : Fin (t + 1),
      (Fin.cons s (fun i => s * ((N.getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d)) + k i) :
          Fin (t + 1) → ZMod (F.order d)) j =
        s * ((N.getD (j : ℕ) 0 : ℕ) : ZMod (F.order d)) +
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j := fun j =>
    Fin.cases (by simp only [Fin.cons_zero, Fin.val_zero, hℓ0, mul_one, add_zero])
      (fun i => by simp only [Fin.cons_succ, Fin.val_succ]) j
  have hNlen : N.length = t + 1 := length_normVanishingCoeffsNat (F.order d) t xs
  refine Prod.ext ?_ ?_
  · simp only [realWordView, simWordViewOf]
    rw [List.ofFn_succ, Fin.cons_zero]
    congr 1
    apply List.ext_getElem
    · simp [length_normVanishingCoeffsNat]
    · intro i h₁ _
      have hi : i < t := by simpa using h₁
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip, List.getElem_tail,
        Fin.cons_succ, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val]
      congr 1
      rw [List.getD_eq_getElem (l := N) (d := 0) (n := i + 1) (by omega), smul_smul,
        ← add_smul, mul_comm]
  · simp only [realWordView, simWordViewOf]
    refine List.map_congr_left fun x hx => Prod.ext rfl ?_
    have hK : ((hornerModNat (F.order d) x (0 :: List.ofFn fun i => (k i).val) : ℕ) :
          ZMod (F.order d)) =
        ∑ j : Fin (t + 1),
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) := by
      rw [hornerModNat_cast, Polynomial.eval_ofCoeffList]
      have hmap : (0 :: List.ofFn fun i => (k i).val).map (Nat.cast : ℕ → ZMod (F.order d)) =
          List.ofFn (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) := by
        rw [List.ofFn_succ]
        simp [List.map_ofFn, Function.comp_def]
      rw [hmap, evalCoeffList_ofFn]
    have hreal : ∑ j : Fin (t + 1),
        (Fin.cons s (fun i => s * ((N.getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d)) + k i) :
          Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) =
        ∑ j : Fin (t + 1),
          (Fin.cons 0 k : Fin (t + 1) → ZMod (F.order d)) j * (x : ZMod (F.order d)) ^ (j : ℕ) := by
      simp_rw [hcoef, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hN,
        normVanishingCoeffsNat_eval_zero_of_mem hlen hxs hx, mul_zero, zero_add]
    dsimp only
    rw [hreal, ← hK, ZMod.val_natCast_of_lt (hornerModNat_lt (F.prime_order d).pos _ _)]

/-- **Exact simulation under ideal uniform residues.** For a coalition of at most `t` nonzero
nodes, the real view distribution for secret `s` is the image of uniform `k` under the
deterministic simulator fed only `s • g`. -/
private theorem realWordViewDist_eq_map_simWordViewOf (d : F.Desc) {t : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ t) (hxs : ∀ x ∈ xs, (x : ZMod (F.order d)) ≠ 0)
    (s : ZMod (F.order d)) :
    realWordViewDist F d t xs s =
      (PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map fun k =>
        simWordViewOf F d t xs (F.encode d (s • F.generator d))
          (List.ofFn fun i => (k i).val) := by
  let τ : (Fin t → ZMod (F.order d)) ≃ (Fin t → ZMod (F.order d)) :=
    Equiv.addLeft fun i => s *
      (((normVanishingCoeffsNat (F.order d) t xs).getD ((i : ℕ) + 1) 0 : ℕ) : ZMod (F.order d))
  calc realWordViewDist F d t xs s
      = ((PMF.uniformOfFintype (Fin t → ZMod (F.order d))).map τ).map
          (realWordView F d t xs s) := by
        rw [realWordViewDist, PMF.uniformOfFintype_map_equiv τ]
    _ = _ := by
        rw [PMF.map_comp]
        congr 1
        funext k
        exact realWordView_shift_eq_simWordViewOf F d hlen hxs s k

/-- **Faithfulness of the word-level view.** For Shamir parameters over `ZMod q` and any listing
`l` of coalition members, the real word-level view is exactly the encoding of the typed Feldman
view: the commitments `commit params g s r` and the Shamir shares of the listed parties. -/
theorem realWordView_eq_commit_share (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) (l : List Party)
    (s : ZMod (F.order d)) (r : Shamir.Randomness params) :
    realWordView F d params.threshold (l.map fun i => (params.point i).val) s r =
      (List.ofFn fun j => F.encode d (commit params (F.generator d) r s j),
        l.map fun i => ((params.point i).val, (Shamir.share params r s i).val)) := by
  refine Prod.ext ?_ ?_
  · simp only [realWordView, List.ofFn_inj]
    funext j
    cases j using Fin.cases <;> simp [commit]
  · simp only [realWordView, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, ZMod.natCast_zmod_val, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Shamir.share,
      Shamir.Polynomial.sharingPolynomial, Shamir.Polynomial.tailPolynomial,
      _root_.Polynomial.eval_add, _root_.Polynomial.eval_C, _root_.Polynomial.eval_mul,
      _root_.Polynomial.eval_X]
    congr 3
    let q := (_root_.Polynomial.degreeLTEquiv (ZMod (F.order d)) params.threshold).symm r
    by_cases h0 : q.val = 0
    · have hr : ∀ k, r k = 0 := fun k => by
        have hc := congrFun ((_root_.Polynomial.degreeLTEquiv (ZMod (F.order d))
          params.threshold).apply_symm_apply r) k
        change q.val.coeff k.val = r k at hc
        rw [h0, _root_.Polynomial.coeff_zero] at hc
        exact hc.symm
      simp [q, h0, hr]
    · have hnd : q.val.natDegree < params.threshold :=
        (_root_.Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (_root_.Polynomial.mem_degreeLT.mp q.property)
      rw [show (_root_.Polynomial.degreeLTEquiv _ _).symm r = q from rfl,
        _root_.Polynomial.eval_eq_sum_range' hnd, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : q.val.coeff k.val = r k :=
        congrFun ((_root_.Polynomial.degreeLTEquiv (ZMod (F.order d))
          params.threshold).apply_symm_apply r) k
      rw [hc, pow_succ]
      ring

/-- The coalition nodes `(params.point i).val` of an unauthorized coalition `I` satisfy the
validity hypothesis of the asymptotic reduction. -/
theorem coalition_valid_of_params (d : F.Desc) {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod (F.order d)) Party) {I : Finset Party}
    (hI : I.card ≤ params.threshold) :
    (I.toList.map fun i => (params.point i).val).length ≤ params.threshold ∧
      ∀ x ∈ I.toList.map (fun i => (params.point i).val), (x : ZMod (F.order d)) ≠ 0 := by
  refine ⟨by simpa using hI, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  simpa only [ZMod.natCast_zmod_val] using params.point_nonzero i

end ViewSemantics

/-! ### Uniform strict-PPT certificates -/

section Efficiency

variable (F : PrimeOrderGroupFamily)

/-- The normalized vanishing coefficients over computed group parameters are computable in
polynomial time. -/
private theorem computableInPolyTime_normVanishingCoeffsNat {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {t : α → ℕ} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d input F.encDesc) (ht : ComputableInPolyTime t input encUnary)
    (hxs : ComputableInPolyTime xs input (encList encNat)) :
    ComputableInPolyTime (fun a => normVanishingCoeffsNat (F.order (d a)) (t a) (xs a))
      input (encList encNat) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  have hℓ := computableInPolyTime_vanishingCoeffsNat (fun a => (F.prime_order (d a)).pos) hq hxs
  have hc : ComputableInPolyTime
      (fun a => (vanishingCoeffsNat (F.order (d a)) (xs a)).headD 0) input encNat := by polytime
  have htake : ComputableInPolyTime
      (fun a => (vanishingCoeffsNat (F.order (d a)) (xs a) ++ List.replicate (t a) 0).take
        (t a + 1))
      input (encList encNat) := by polytime
  unfold normVanishingCoeffsNat
  refine ComputableInPolyTime.mapWith (encP := encProd F.encDesc encNat) (encA := encNat)
    (f := fun p : (F.Desc × ℕ) × ℕ =>
      PrimeOrderGroupFamily.extractNat (F.order p.1.1) p.1.2 p.2 0 0)
    (par := fun a => (d a, (vanishingCoeffsNat (F.order (d a)) (xs a)).headD 0)) ?_
    (by polytime) htake
  exact PrimeOrderGroupFamily.computableInPolyTime_extractNat
    (by polytime) (by polytime) (by polytime) (.const 0) (.const 0)

/-- The deterministic simulator `simWordViewOf` is computable in polynomial time. -/
private theorem computableInPolyTime_simWordViewOf {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {t : α → ℕ} {xs : α → List ℕ} {Sw : α → List Bool} {ks : α → List ℕ}
    (hd : ComputableInPolyTime d input F.encDesc) (ht : ComputableInPolyTime t input encUnary)
    (hxs : ComputableInPolyTime xs input (encList encNat))
    (hSw : ComputableInPolyTime Sw input encBits)
    (hks : ComputableInPolyTime ks input (encList encNat)) :
    ComputableInPolyTime (fun a => simWordViewOf F (d a) (t a) (xs a) (Sw a) (ks a))
      input encWordView := by
  have hN := computableInPolyTime_normVanishingCoeffsNat F hd ht hxs
  have hzip : ComputableInPolyTime
      (fun a => (normVanishingCoeffsNat (F.order (d a)) (t a) (xs a)).tail.zip (ks a))
      input (encList (encProd encNat encNat)) := by polytime
  have hg : ComputableInPolyTime (fun a => F.encode (d a) (F.generator (d a))) input encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  let EC := encProd (encProd F.encDesc (encProd encBits encBits)) (encProd encNat encNat)
  have hcom : ComputableInPolyTime
      (fun p : (F.Desc × List Bool × List Bool) × ℕ × ℕ =>
        F.add (p.1.1, F.smul (p.1.1, p.2.1, p.1.2.1), F.smul (p.1.1, p.2.2, p.1.2.2)))
      EC encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_add_comp (by polytime)
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp (by polytime) (by polytime)
        (by polytime))
      (PrimeOrderGroupFamily.computableInPolyTime_smul_comp (by polytime) (by polytime)
        (by polytime))
  have hcoms := ComputableInPolyTime.mapWith (encP := encProd F.encDesc (encProd encBits encBits))
    (encA := encProd encNat encNat) hcom (hd.prod (hSw.prod hg)) hzip
  have hcommits : ComputableInPolyTime
      (fun a => Sw a :: ((normVanishingCoeffsNat (F.order (d a)) (t a) (xs a)).tail.zip
        (ks a)).map (fun p => F.add (d a, F.smul (d a, p.1, Sw a),
          F.smul (d a, p.2, F.encode (d a) (F.generator (d a))))))
      input (encList encBits) := by polytime
  let ES := encProd (encProd F.encDesc (encList encNat)) encNat
  have hsh : ComputableInPolyTime
      (fun p : (F.Desc × List ℕ) × ℕ => (p.2, hornerModNat (F.order p.1.1) p.2 (0 :: p.1.2)))
      ES (encProd encNat encNat) :=
    (by polytime : ComputableInPolyTime (fun p : (F.Desc × List ℕ) × ℕ => p.2) ES encNat).prod
      (computableInPolyTime_hornerModNat (fun p => (F.prime_order p.1.1).pos)
        (F.computableInPolyTime_order.comp (by polytime)) (by polytime) (by polytime))
  have hshares := ComputableInPolyTime.mapWith (encP := encProd F.encDesc (encList encNat))
    (encA := encNat) hsh (hd.prod hks) hxs
  exact hcommits.prod hshares

/-- Uniform strict-PPT Feldman view simulator: for polynomial-time threshold and coalition maps,
`simViewWord` is uniformly strict PPT on inputs `(n, d, S)`. -/
theorem isPPTOn_simViewWord {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat)) :
    IsPPTOn (encSimInput F) encWordView
      (fun inp => simViewWord F threshold coalition inp.1 inp.2.1 inp.2.2) := by
  have hd : ComputableInPolyTime (fun inp : ℕ × F.Desc × List Bool => inp.2.1)
      (encSimInput F) F.encDesc := by polytime
  have hq : ComputableInPolyTime (fun inp : ℕ × F.Desc × List Bool => F.order inp.2.1)
      (encSimInput F) encNat := F.computableInPolyTime_order.comp hd
  have ht : ComputableInPolyTime (fun inp : ℕ × F.Desc × List Bool => threshold inp.2.1)
      (encSimInput F) encUnary := hthreshold.comp hd
  have hwidth : ComputableInPolyTime
      (fun inp : ℕ × F.Desc × List Bool => inp.1 + threshold inp.2.1 + (F.order inp.2.1).size)
      (encSimInput F) encUnary := by polytime
  have hsample := (isPPTOn_sampleModNat hwidth hq).replicate ht
  unfold simViewWord
  refine hsample.map_with ?_
  let E := encProd (encSimInput F) (encList encNat)
  have hd' : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.1.2.1)
      E F.encDesc := by polytime
  have hSw : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.1.2.2)
      E encBits := by polytime
  have hks : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List ℕ => p.2)
      E (encList encNat) := by polytime
  exact computableInPolyTime_simWordViewOf F hd' (hthreshold.comp hd') (hcoalition.comp hd')
    hSw hks

/-- The discrete-logarithm adversary `recoveryToDLWord` is uniformly strict PPT whenever the
secret-recovery adversary is. -/
theorem isPPTOn_recoveryToDLWord {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    {A : ℕ → F.Desc × WordView → ProbComp (List Bool)}
    (hA : IsPPTOn (encAdvInput F) encBits (fun inp => A inp.1 inp.2)) :
    IsPPTOn (encSimInput F) encBits
      (fun inp => recoveryToDLWord F threshold coalition A inp.1 inp.2) := by
  unfold recoveryToDLWord
  refine (isPPTOn_simViewWord F hthreshold hcoalition).bind_with ?_
  refine hA.preprocess
    (prepare := fun pair : (ℕ × F.Desc × List Bool) × WordView =>
      (pair.1.1, pair.1.2.1, pair.2)) ?_
  fun_prop

end Efficiency

/-! ### Statistical closeness of the simulator and the asymptotic DL reduction -/

section Reduction

open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

private theorem eval_sampleModNat_residue (width q : ℕ) :
    ProbComp.eval (ProbComp.sampleModNat width q) =
      (ProbComp.eval ((Nat.cast : ℕ → ZMod q) <$> ProbComp.sampleModNat width q)).map
        ZMod.val := by
  rw [ProbComp.eval_map, ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
  congr 1 with i : 1
  simp only [Function.comp_apply, ZMod.val_natCast, Nat.mod_mod]

/-- The law of `simViewWord`: the deterministic simulator applied to independent residues
drawn by `sampleModNat`. -/
private theorem eval_simViewWord (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ) (n : ℕ)
    (d : F.Desc) (Sw : List Bool) :
    ProbComp.eval (simViewWord F threshold coalition n d Sw) =
      (Probability.PMF.pi fun _ : Fin (threshold d) =>
          (ProbComp.eval (ProbComp.sampleModNat (n + threshold d + (F.order d).size)
            (F.order d))).map (Nat.cast : ℕ → ZMod (F.order d))).map fun k =>
        simWordViewOf F d (threshold d) (coalition d) Sw (List.ofFn fun i => (k i).val) := by
  rw [simViewWord, ProbComp.eval_map,
    ProbComp.eval_replicateFin_map (eval_sampleModNat_residue _ _), ProbComp.eval_replicateFin,
    PMF.map_comp]
  simp only [ProbComp.eval_map, Function.comp_def]

private theorem natCast_mul_div_two_pow_le (n t q : ℕ) :
    (t : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ (n + t + q.size)) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hq : (q : ℝ≥0∞) ≤ 2 ^ q.size := by exact_mod_cast (Nat.lt_size_self q).le
  have ht : (t : ℝ≥0∞) ≤ 2 ^ t := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hX : (2 : ℝ≥0∞) ^ t * 2 ^ q.size ≠ 0 := by positivity
  have hXt : (2 : ℝ≥0∞) ^ t * 2 ^ q.size ≠ ⊤ := by finiteness
  calc (t : ℝ≥0∞) * ((q : ℝ≥0∞) / 2 ^ (n + t + q.size))
      = (t * q) / 2 ^ (n + t + q.size) := (mul_div_assoc _ _ _).symm
    _ ≤ (2 ^ t * 2 ^ q.size) / 2 ^ (n + t + q.size) := by gcongr
    _ = 1 * (2 ^ t * 2 ^ q.size) / (2 ^ n * (2 ^ t * 2 ^ q.size)) := by
        rw [one_mul, pow_add, pow_add, mul_assoc]
    _ = 1 / 2 ^ n := ENNReal.mul_div_mul_right _ _ hX hXt
    _ = (2 : ℝ≥0∞)⁻¹ ^ n := by rw [one_div, ENNReal.inv_pow]

/-- **Statistical simulation of Feldman views** (Feldman 1987): for a coalition of at most `t`
nonzero nodes and every secret `s`, the computable simulator fed only `(n, d, s • g)` outputs a
view within total-variation distance `2⁻ⁿ` of the real Feldman view. -/
theorem closeTo_realWordViewDist_simViewWord (threshold : F.Desc → ℕ)
    (coalition : F.Desc → List ℕ) (n : ℕ) (d : F.Desc)
    (hlen : (coalition d).length ≤ threshold d)
    (hxs : ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0) (s : ZMod (F.order d)) :
    CloseTo (realWordViewDist F d (threshold d) (coalition d) s)
      (ProbComp.eval (simViewWord F threshold coalition n d (F.encode d (s • F.generator d))))
      ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  rw [realWordViewDist_eq_map_simWordViewOf F d hlen hxs s, eval_simViewWord]
  refine CloseTo.map (CloseTo.mono ?_ (natCast_mul_div_two_pow_le n (threshold d) (F.order d))) _
  have h := (closeTo_uniform_sampleModNat (n + threshold d + (F.order d).size)
    (F.order d)).iid (threshold d)
  simpa only [Probability.PMF.iid_eq_pi, Probability.PMF.pi_uniformOfFintype] using h

/-- **Concrete family-level secret-recovery reduction** (Feldman 1987): at every security
parameter `n`, the probability that `A` recovers the secret from the real view is at most the
discrete-logarithm success probability of `recoveryToDLWord` plus `2⁻ⁿ`. -/
theorem succProbability_secretRecoveryGame_le (setup : ℕ → PMF F.Desc)
    (threshold : F.Desc → ℕ) (coalition : F.Desc → List ℕ)
    (A : ℕ → F.Desc × WordView → ProbComp (List Bool)) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0) :
    Game.succProbability (secretRecoveryGame F setup threshold coalition A n) ≤
      Game.succProbability (F.discreteLogGame setup (recoveryToDLWord F threshold coalition A) n) +
        (2 : ℝ≥0)⁻¹ ^ n := by
  have hclose : CloseTo (secretRecoveryGame F setup threshold coalition A n)
      (F.discreteLogGame setup (recoveryToDLWord F threshold coalition A) n)
      ((2 : ℝ≥0∞)⁻¹ ^ n) := by
    unfold secretRecoveryGame PrimeOrderGroupFamily.discreteLogGame recoveryToDLWord
    peel_binds
    have key := (closeTo_realWordViewDist_simViewWord F threshold coalition n d (hvalid d d_mem).1
      (hvalid d d_mem).2 s).bind_left fun view =>
        (ProbComp.eval (A n (d, view))).bind fun out =>
          PMF.pure (decide ((ofBits out : ZMod (F.order d)) = s))
    simp only [ProbComp.eval_bind]
    convert key using 1
    exact PMF.bind_bind _ _ _
  have h := hclose {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal]
  simpa [ENNReal.inv_pow] using h

/-- Asymptotic computational secrecy (secret recovery / one-wayness) of Feldman VSS under
`PrimeOrderGroupFamily.DiscreteLog`: for polynomial-time threshold and coalition maps whose
coalitions have at most `threshold d` nonzero nodes modulo `q`, every uniform strict-PPT adversary
recovers a uniformly random dealer secret from the real Feldman view with negligible probability.
-/
theorem negligible_secretRecoveryGame_of_discreteLog (setup : ℕ → PMF F.Desc)
    (hDL : F.DiscreteLog setup) {threshold : F.Desc → ℕ} {coalition : F.Desc → List ℕ}
    (hthreshold : ComputableInPolyTime threshold F.encDesc encUnary)
    (hcoalition : ComputableInPolyTime coalition F.encDesc (encList encNat))
    (hvalid : ∀ n, ∀ d ∈ (setup n).support, (coalition d).length ≤ threshold d ∧
      ∀ x ∈ coalition d, (x : ZMod (F.order d)) ≠ 0)
    {A : ℕ → F.Desc × WordView → ProbComp (List Bool)}
    (hA : IsPPTOn (encAdvInput F) encBits (fun inp => A inp.1 inp.2)) :
    Negligible fun n => Game.succProbability (secretRecoveryGame F setup threshold coalition A n) :=
  by
  have hdl := hDL _ (isPPTOn_recoveryToDLWord F hthreshold hcoalition hA)
  negligible using fun n =>
    succProbability_secretRecoveryGame_le F setup threshold coalition A n (hvalid n)

end Reduction


end Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman
