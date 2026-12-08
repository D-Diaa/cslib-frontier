/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Tactic.NatDegree

/-!
# Tests for `nat_degree`

Covers all supported univariate polynomial constructors, all three goal shapes (`natDegree ≤`,
`natDegree <`, `degree <` including `d = 0` empty sums), local `let` expansion, RHS-atom
preservation, quantified and `degree <` hypotheses, cyclic-hypothesis termination, non-module
`HSMul`, `hi`-escape fallback in `Finset.prod`, and outer metavariable isolation.
-/

open Polynomial

example {R : Type*} [CommRing R] (a b : R) (k d : ℕ) (p q : R[X])
    (hp : p.natDegree ≤ d) (hq : q.natDegree = d) :
    ((0 : R[X]) + 1 + (k : R[X]) + ((-3 : ℤ) : R[X]) + C a - C b * X ^ k +
      a • (-p) + C a * q).natDegree ≤ max k d := by nat_degree

example {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p q : R[X]) (dp dq : ℕ)
    (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) :
    ((p.map f).derivative + (p.comp q).map f + (p.comp (-X + C 1)).map f).natDegree ≤
      dp * dq + dp := by nat_degree

example {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R) (n : ℕ) (c : Fin n → R) :
    (∏ i ∈ s, (X + C (f i))).natDegree ≤ s.card ∧
      (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) ∧
      (∑ k ∈ Finset.range (n + 1), C (f k) * X ^ k).natDegree < (Finset.range (n + 1)).card :=
  ⟨by nat_degree, by nat_degree, by nat_degree⟩

example {R : Type*} [CommRing R] (p q : R[X]) (n : ℕ) (hn : 0 < n)
    (hp : p.degree < n) (hq : q.degree < n) : (p + q).degree < n ∧ p.natDegree ≤ n - 1 :=
  ⟨by nat_degree, by nat_degree⟩

-- Local `let` expansion and RHS-atom preservation across all 5 shapes.
example {R : Type*} [CommRing R] (a : R) (k : ℕ) (s : Finset ℕ) : True := by
  let g : R[X] := C a * X ^ 3 + 1
  have _ : g.natDegree ≤ 3 := by nat_degree
  let q : R[X] := X - X
  have _ : q.natDegree ≤ q.natDegree := by nat_degree
  have _ : (q + 0).natDegree ≤ q.natDegree := by nat_degree
  have _ : (X * q).natDegree ≤ 1 + q.natDegree := by nat_degree
  have _ : (q ^ k).natDegree ≤ k * q.natDegree := by nat_degree
  have _ : (∏ _i ∈ s, q).natDegree ≤ s.card * q.natDegree := by nat_degree
  trivial

-- Cyclic / self-loop degree hypotheses terminate cleanly without looping.
example {R : Type*} [CommRing R] (f g : R[X] → R[X]) (p : R[X]) (d : ℕ)
    (_hself : ∀ x : R[X], x.natDegree ≤ x.natDegree)
    (_h1 : ∀ x : R[X], (f x).natDegree ≤ (g x).natDegree)
    (_h2 : ∀ x : R[X], (g x).natDegree ≤ (f x).natDegree)
    (_hd : (g p).natDegree ≤ d) : (g p + 0).natDegree ≤ d := by nat_degree

-- Dependent membership proof `hi` in a bound falls back safely instead of escaping scope.
example {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → R[X])
    (_h : ∀ i (hi : i ∈ s), (f i).natDegree ≤ (if hi = hi then 1 else 2))
    (_hfallback : (∏ i ∈ s, f i).natDegree ≤ s.card) :
    (∏ i ∈ s, f i).natDegree ≤ s.card := by nat_degree

-- `inAtoms` and `lookupLocalBound?` do not assign unassigned outer metavariables.
example {R : Type*} [CommRing R] (p : R[X]) (_hp : p.natDegree ≤ 1) :
    ∃ q : R[X], (q.natDegree ≤ 1 → (p + 0).natDegree ≤ 1) ∧ q = 0 := by
  refine ⟨_, fun _ => ?_, rfl⟩
  nat_degree

-- Non-module `HSMul` (self-action `p • q` on `R[X]`) falls back cleanly without error.
example {R : Type*} [CommRing R] (p q : R[X]) (_h : (p • q).natDegree ≤ 2) :
    (p • q + 0).natDegree ≤ 2 := by nat_degree
