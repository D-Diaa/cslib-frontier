/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.IdealMoebius
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.PrimeIdealEulerProduct
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Combinatorial Rosser–Buchstab Sieve and Iterations for Number Fields

Formalizes Zaman (2015) Section 2.1–2.2 ([Zaman2015], pp. 7–9):

* `NormPrimeOrder R` and `canonicalNormPrimeOrder R`: norm-respecting total orderings on
  `HeightOneSpectrum R`, with order comparisons `(2.6)` comparing `V(m)`, `S(A, m)` against
  `V(N m)`, `S(A, N m)`.
* Decreasing prime lists, truncation predicates `ValidChain` (`(2.7)`) and `ValidBoundaryChain`
  (`(2.10)`, `(2.13)`), and Rosser–Buchstab truncated sieve weights `rosserWeight`.
* Combinatorial sieve inequalities `(2.3)`–`(2.4)` and exact Buchstab identities `(2.8)`–`(2.13)`
  for both `siftedSum` (`S(A, z)`) and `prodFactor` (`V(z)`).

Note on `(2.3)`: in [Zaman2015] p. 8 eq. `(2.3)`, the middle sum is printed as `∑_{d ∣ n} μ_K(d)`;
for primes `p ∣ n` with `p ∤ P(z)`, `∑_{d ∣ n} λ_d⁻` only sees divisors of `(n, P(z))` (hence equals
`1` when `n` is a prime not dividing `P(z)`, whereas `∑_{d ∣ n} μ_K(d) = 0`). The true
combinatorial inequality proved here is over `d ∣ (n, P(z))` (`n ⊔ P(z)`), matching
`S(A, z) = ∑_{d ∣ P(z)} μ_K(d) |A_d|`.

## Main definitions

* `Cslib.NumberTheory.ZeroDimensionalSieve.NormPrimeOrder`: bundled norm-respecting total order
  on `HeightOneSpectrum R` (`p < q → absNorm p.asIdeal ≤ absNorm q.asIdeal`).
* `Cslib.NumberTheory.ZeroDimensionalSieve.canonicalNormPrimeOrder`: canonical `NormPrimeOrder R`
  when `[Ring.HasFiniteQuotients R]`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.ValidChain`,
  `Cslib.NumberTheory.ZeroDimensionalSieve.ValidBoundaryChain`: truncation predicates for `(2.7)`
  and `(2.10)`/`(2.13)`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.rosserWeight`: combinatorial Rosser–Buchstab weight
  `λ_d^±` supported on `d ∣ ∏ p ∈ S, p.asIdeal`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve`: bundled sieve problem data `(A, P, X, g)`.

## Main results

* `Cslib.NumberTheory.ZeroDimensionalSieve.sum_idealDivisors_rosserWeight_le_moebius`,
  `Cslib.NumberTheory.ZeroDimensionalSieve.sum_idealDivisors_moebius_le_rosserWeight`: `(2.3)`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.weightedSiftSum_minus_le_siftedSum`,
  `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.siftedSum_le_weightedSiftSum_plus`: `(2.4)`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.siftedSum_eq_weightedSiftSum_plus_sub`,
  `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.siftedSum_eq_weightedSiftSum_minus_add`:
  `(2.8)`–`(2.9)`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.prodFactor_eq_mainWeightSum_plus_sub`,
  `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.prodFactor_eq_mainWeightSum_minus_add`:
  `(2.11)`–`(2.12)`.

## References

* [A. Zaman, *On the least prime ideal and Siegel zeros*, arXiv:1506.01635v1][Zaman2015]
-/

public section

namespace Cslib.NumberTheory.ZeroDimensionalSieve

open Cslib.ForMathlib.NumberTheory.DedekindZeta Ideal IsDedekindDomain
  UniqueFactorizationMonoid

section Order

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A norm-respecting total ordering on height-one prime ideals ([Zaman2015], §2.2, p. 8). -/
structure NormPrimeOrder (R : Type*) [CommRing R] [IsDedekindDomain R] where
  /-- The underlying linear order on `HeightOneSpectrum R`. -/
  ord : LinearOrder (HeightOneSpectrum R)
  /-- Norm monotonicity: `p < q → N p ≤ N q`. -/
  absNorm_le_of_lt : ∀ {p q : HeightOneSpectrum R}, ord.lt p q →
    Ideal.absNorm p.asIdeal ≤ Ideal.absNorm q.asIdeal

/-- Canonical norm-respecting total order on `HeightOneSpectrum R`, breaking ties in
`Ideal.absNorm` via a countable encoding. -/
noncomputable def canonicalNormPrimeOrder (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] : NormPrimeOrder R where
  ord :=
    letI := Encodable.ofCountable (HeightOneSpectrum R)
    LinearOrder.lift'
      (fun p : HeightOneSpectrum R ↦ toLex (Ideal.absNorm p.asIdeal, Encodable.encode p))
      (fun _ _ h ↦ Encodable.encode_injective (congrArg (fun x ↦ (ofLex x).2) h))
  absNorm_le_of_lt {p q} hpq := by
    let := Encodable.ofCountable (HeightOneSpectrum R)
    change (toLex (Ideal.absNorm p.asIdeal, Encodable.encode p)) <
        (toLex (Ideal.absNorm q.asIdeal, Encodable.encode q)) at hpq
    rcases Prod.Lex.lt_iff.mp hpq with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- `(2.6)` ([Zaman2015], p. 8): for any norm-respecting order `ord`,
`N p < N m` implies `p < m`. -/
theorem NormPrimeOrder.lt_of_absNorm_lt (ord : NormPrimeOrder R)
    {p m : HeightOneSpectrum R}
    (hpm : (Ideal.absNorm p.asIdeal : ℝ) < Ideal.absNorm m.asIdeal) :
    ord.ord.lt p m := by
  let := ord.ord
  have hnat : Ideal.absNorm p.asIdeal < Ideal.absNorm m.asIdeal := by exact_mod_cast hpm
  rcases lt_trichotomy p m with h | rfl | h
  · exact h
  · exact absurd hnat (lt_irrefl _)
  · exact absurd (ord.absNorm_le_of_lt h) hnat.not_ge

end Order

section DecreasingLists

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private def revRel (ord : LinearOrder (HeightOneSpectrum R))
    (a b : HeightOneSpectrum R) : Prop :=
  ord.le b a

omit [IsDedekindDomain R] in
private theorem instIsTransRev (ord : LinearOrder (HeightOneSpectrum R)) :
    IsTrans (HeightOneSpectrum R) (revRel ord) :=
  ⟨fun _ _ _ h1 h2 ↦ ord.le_trans _ _ _ h2 h1⟩

omit [IsDedekindDomain R] in
private theorem instIsAntisymmRev (ord : LinearOrder (HeightOneSpectrum R)) :
    Std.Antisymm (revRel ord) :=
  ⟨fun _ _ h1 h2 ↦ ord.le_antisymm _ _ h2 h1⟩

omit [IsDedekindDomain R] in
private theorem instIsTotalRev (ord : LinearOrder (HeightOneSpectrum R)) :
    Std.Total (revRel ord) :=
  ⟨fun a b ↦ ord.le_total b a⟩

/-- The strictly decreasing list of elements of a finite set `T : Finset (HeightOneSpectrum R)`
with respect to a total order `ord`. -/
def decList (ord : LinearOrder (HeightOneSpectrum R))
    (T : Finset (HeightOneSpectrum R)) : List (HeightOneSpectrum R) :=
  letI : DecidableRel (revRel ord) := fun a b ↦ ord.toDecidableLE b a
  letI := instIsTransRev ord
  letI := instIsAntisymmRev ord
  letI := instIsTotalRev ord
  T.sort (revRel ord)

omit [IsDedekindDomain R] in
@[simp]
theorem decList_empty (ord : LinearOrder (HeightOneSpectrum R)) : decList ord ∅ = [] := by
  let : DecidableRel (revRel ord) := fun a b ↦ ord.toDecidableLE b a
  let := instIsTransRev ord
  let := instIsAntisymmRev ord
  let := instIsTotalRev ord
  rw [decList]
  exact Finset.sort_empty (revRel ord)

omit [IsDedekindDomain R] in
@[simp]
theorem mem_decList (ord : LinearOrder (HeightOneSpectrum R))
    {T : Finset (HeightOneSpectrum R)} {p : HeightOneSpectrum R} :
    p ∈ decList ord T ↔ p ∈ T := by
  let : DecidableRel (revRel ord) := fun a b ↦ ord.toDecidableLE b a
  let := instIsTransRev ord
  let := instIsAntisymmRev ord
  let := instIsTotalRev ord
  rw [decList]
  exact Finset.mem_sort (revRel ord)

omit [IsDedekindDomain R] in
@[simp]
theorem length_decList (ord : LinearOrder (HeightOneSpectrum R))
    (T : Finset (HeightOneSpectrum R)) : (decList ord T).length = T.card := by
  let : DecidableRel (revRel ord) := fun a b ↦ ord.toDecidableLE b a
  let := instIsTransRev ord
  let := instIsAntisymmRev ord
  let := instIsTotalRev ord
  rw [decList]
  exact Finset.length_sort (revRel ord)

omit [IsDedekindDomain R] in
theorem decList_nodup (ord : LinearOrder (HeightOneSpectrum R))
    (T : Finset (HeightOneSpectrum R)) : (decList ord T).Nodup := by
  let : DecidableRel (revRel ord) := fun a b ↦ ord.toDecidableLE b a
  let := instIsTransRev ord
  let := instIsAntisymmRev ord
  let := instIsTotalRev ord
  rw [decList]
  exact Finset.sort_nodup T (revRel ord)

omit [IsDedekindDomain R] in
theorem decList_pairwise_gt (ord : LinearOrder (HeightOneSpectrum R))
    (T : Finset (HeightOneSpectrum R)) : (decList ord T).Pairwise (fun a b ↦ ord.lt b a) := by
  let := ord
  let : DecidableRel (revRel ord) := fun a b ↦ ord.toDecidableLE b a
  let := instIsTransRev ord
  let := instIsAntisymmRev ord
  let := instIsTotalRev ord
  have hle : (decList ord T).Pairwise (revRel ord) := by
    rw [decList]
    exact Finset.pairwise_sort T (revRel ord)
  exact (hle.and (decList_nodup ord T)).imp fun ⟨hba, hab⟩ ↦ lt_of_le_of_ne hba hab.symm

omit [IsDedekindDomain R] in
theorem decList_insert_of_gt (ord : LinearOrder (HeightOneSpectrum R))
    {p : HeightOneSpectrum R} {T' : Finset (HeightOneSpectrum R)}
    (hgt : ∀ q ∈ T', ord.lt q p) :
    decList ord (insert p T') = p :: decList ord T' := by
  let := ord
  let : DecidableRel (revRel ord) := fun a b ↦ ord.toDecidableLE b a
  let := instIsTransRev ord
  let := instIsAntisymmRev ord
  let := instIsTotalRev ord
  have h1 : ∀ q ∈ T', revRel ord p q := fun q hq ↦ (hgt q hq).le
  have h2 : p ∉ T' := fun hp ↦ (lt_irrefl p) (hgt p hp)
  rw [decList, decList]
  exact Finset.sort_insert (revRel ord) h1 h2

/-- `(2.7)` ([Zaman2015], p. 9): chain truncation condition for `D⁺` (`checkNow = true`) and
`D⁻` (`checkNow = false`) along a decreasing prime-ideal prefix `pfx`. -/
def ValidChain (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) : List (HeightOneSpectrum R) → Prop
  | [] => True
  | p :: rest =>
      (if checkNow then (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) else True) ∧
        ValidChain (!checkNow) y (pfx ++ [p]) rest

@[simp]
theorem validChain_nil (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) : ValidChain checkNow y pfx [] ↔ True :=
  Iff.rfl

@[simp]
theorem validChain_cons (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (p : HeightOneSpectrum R)
    (rest : List (HeightOneSpectrum R)) :
    ValidChain checkNow y pfx (p :: rest) ↔
      (if checkNow then (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) else True) ∧
        ValidChain (!checkNow) y (pfx ++ [p]) rest :=
  Iff.rfl

/-- Elementwise index characterization of `ValidChain` matching `(2.7)`. -/
theorem validChain_iff_forall (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx l : List (HeightOneSpectrum R)) :
    ValidChain checkNow y pfx l ↔
      ∀ (i : ℕ) (hi : i < l.length),
        (i % 2 = if checkNow then 0 else 1) →
          (Ideal.absNorm l[i].asIdeal : ℝ) < y (pfx ++ l.take (i + 1)) := by
  induction l generalizing checkNow pfx with
  | nil => simp
  | cons p rest ih =>
      rw [validChain_cons, ih (!checkNow) (pfx ++ [p])]
      constructor
      · rintro ⟨hp, hrest⟩ i hi hmod
        cases i with
        | zero =>
            have hc : checkNow = true := by cases checkNow <;> simp_all
            simpa [hc] using hp
        | succ j =>
            have hmod' : j % 2 = if !checkNow then 0 else 1 := by
              cases checkNow <;> simp_all <;> omega
            simpa [List.append_assoc] using hrest j (Nat.lt_of_succ_lt_succ hi) hmod'
      · intro h
        refine ⟨?_, fun j hj hmod ↦ ?_⟩
        · cases checkNow
          · simp
          · simpa using h 0 (Nat.zero_lt_succ _) (by simp)
        · have hmod' : (j + 1) % 2 = if checkNow then 0 else 1 := by
            cases checkNow <;> simp_all <;> omega
          simpa [List.append_assoc] using h (j + 1) (Nat.succ_lt_succ hj) hmod'

/-- `(2.10)` / `(2.13)` ([Zaman2015], p. 9): Buchstab boundary chain condition for `S_n(A, z)` and
`V_n(z)`. -/
def ValidBoundaryChain (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) : List (HeightOneSpectrum R) → Prop
  | [] => False
  | [p] => checkNow = true ∧ y (pfx ++ [p]) ≤ (Ideal.absNorm p.asIdeal : ℝ)
  | p :: q :: rest =>
      (if checkNow then (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) else True) ∧
        ValidBoundaryChain (!checkNow) y (pfx ++ [p]) (q :: rest)

@[simp]
theorem validBoundaryChain_nil (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) : ValidBoundaryChain checkNow y pfx [] ↔ False :=
  Iff.rfl

@[simp]
theorem validBoundaryChain_singleton (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (p : HeightOneSpectrum R) :
    ValidBoundaryChain checkNow y pfx [p] ↔
      checkNow = true ∧ y (pfx ++ [p]) ≤ (Ideal.absNorm p.asIdeal : ℝ) :=
  Iff.rfl

@[simp]
theorem validBoundaryChain_cons_cons (checkNow : Bool) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (p q : HeightOneSpectrum R)
    (rest : List (HeightOneSpectrum R)) :
    ValidBoundaryChain checkNow y pfx (p :: q :: rest) ↔
      (if checkNow then (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) else True) ∧
        ValidBoundaryChain (!checkNow) y (pfx ++ [p]) (q :: rest) :=
  Iff.rfl

theorem validBoundaryChain_parity {checkNow : Bool} {y : List (HeightOneSpectrum R) → ℝ}
    {pfx l : List (HeightOneSpectrum R)} (h : ValidBoundaryChain checkNow y pfx l) :
    l.length % 2 = if checkNow then 1 else 0 := by
  induction l generalizing checkNow pfx with
  | nil => simp at h
  | cons p rest ih =>
      cases rest with
      | nil =>
          rcases h with ⟨rfl, _⟩
          simp
      | cons q tail =>
          have h' := ih h.2
          cases checkNow <;> simp_all <;> omega

theorem validBoundaryChain_last_ge {checkNow : Bool} {y : List (HeightOneSpectrum R) → ℝ}
    {pfx l : List (HeightOneSpectrum R)} (h : ValidBoundaryChain checkNow y pfx l) :
    ∃ hne : l ≠ [], y (pfx ++ l) ≤ (Ideal.absNorm (l.getLast hne).asIdeal : ℝ) := by
  induction l generalizing checkNow pfx with
  | nil => simp at h
  | cons p rest ih =>
      cases rest with
      | nil => exact ⟨by simp, h.2⟩
      | cons q tail =>
          obtain ⟨hne, hle⟩ := ih h.2
          refine ⟨by simp, ?_⟩
          simpa [List.append_assoc] using hle

end DecreasingLists

section BuchstabAlgebra

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private lemma sum_powerset_nonempty_eq_sigma {α A : Type*} [DecidableEq α]
    [AddCommMonoid A] (ord : LinearOrder α) (S : Finset α) (g : Finset α → A) :
    ∑ T ∈ S.powerset.filter Finset.Nonempty, g T =
      ∑ p ∈ S, ∑ T' ∈ (S.filter (ord.lt · p)).powerset, g (insert p T') := by
  let := ord
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [Finset.filter_singleton, Finset.not_nonempty_empty]
  rw [Finset.sum_sigma' S (fun p ↦ (S.filter (ord.lt · p)).powerset) (fun p T' ↦ g (insert p T'))]
  refine Finset.sum_nbij'
    (fun T ↦ if hT : T.Nonempty then ⟨T.max' hT, T.erase (T.max' hT)⟩
      else ⟨hS.choose, ∅⟩)
    (fun x ↦ insert x.fst x.snd) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hTS', hne⟩ := Finset.mem_filter.mp hT
    have hTS := Finset.mem_powerset.mp hTS'
    simp only [hne, ↓reduceDIte, Finset.mem_sigma]
    refine ⟨hTS (T.max'_mem hne), Finset.mem_powerset.mpr fun q hq ↦ ?_⟩
    rw [Finset.mem_filter]
    exact ⟨hTS (Finset.mem_of_mem_erase hq),
      lt_of_le_of_ne (T.le_max' q (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq)⟩
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_powerset] at hx
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset_iff.mpr ⟨hx.1, fun q hq ↦ (Finset.mem_filter.mp (hx.2 hq)).1⟩,
      Finset.insert_nonempty _ _⟩
  · intro T hT
    obtain ⟨_, hne⟩ := Finset.mem_filter.mp hT
    simp only [hne, ↓reduceDIte, Finset.insert_erase (T.max'_mem hne)]
  · intro ⟨p, T'⟩ hx
    rw [Finset.mem_sigma, Finset.mem_powerset] at hx
    have hne : (insert p T').Nonempty := Finset.insert_nonempty _ _
    have hmax : (insert p T').max' hne = p := by
      refine le_antisymm (Finset.max'_le (insert p T') hne p fun q hq ↦ ?_)
        (Finset.le_max' (insert p T') p (Finset.mem_insert_self _ _))
      rcases Finset.mem_insert.mp hq with rfl | hq2
      · exact le_rfl
      · exact (Finset.mem_filter.mp (hx.2 hq2)).2.le
    have hnot : p ∉ T' := fun hmem ↦ (lt_irrefl p) (Finset.mem_filter.mp (hx.2 hmem)).2
    simp only [hne, ↓reduceDIte, hmax, Finset.erase_insert hnot]
  · intro T hT
    obtain ⟨_, hne⟩ := Finset.mem_filter.mp hT
    simp only [hne, ↓reduceDIte, Finset.insert_erase (T.max'_mem hne)]

open Classical in
/-- Combinatorial Buchstab weight sum over subsets `T ⊆ S` satisfying `ValidChain`. -/
noncomputable def buchstabWeightSum {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M) : M :=
  ∑ T ∈ S.powerset,
    if ValidChain checkNow y pfx (decList ord T) then
      (-1 : M) ^ T.card * ∏ p ∈ T, f p
    else 0

open Classical in
/-- Combinatorial Buchstab boundary sum of depth `n` over subsets `T ⊆ S` satisfying
`ValidBoundaryChain`. -/
noncomputable def buchstabBoundarySum {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool) (n : ℕ)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M) : M :=
  letI := ord
  ∑ T ∈ S.powerset,
    if hT : T.Nonempty then
      if T.card = n ∧ ValidBoundaryChain checkNow y pfx (decList ord T) then
        (∏ p ∈ T, f p) * ∏ q ∈ S.filter (ord.lt · (T.min' hT)), (1 - f q)
      else 0
    else 0

private lemma buchstabWeightSum_rec {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M) :
    buchstabWeightSum ord checkNow S y pfx f =
      1 - ∑ p ∈ S,
        (if checkNow then if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0
          else f p) *
          buchstabWeightSum ord (!checkNow) (S.filter (ord.lt · p)) y (pfx ++ [p]) f := by
  classical
  let := ord
  let g : Finset (HeightOneSpectrum R) → M := fun T ↦
    if ValidChain checkNow y pfx (decList ord T) then (-1 : M) ^ T.card * ∏ q ∈ T, f q else 0
  have hsplit : S.powerset = insert ∅ (S.powerset.filter Finset.Nonempty) := by
    ext T
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hT
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hT, hne⟩
    · rintro (rfl | ⟨hT, _⟩)
      · exact Finset.empty_subset _
      · exact hT
  have hnot : (∅ : Finset (HeightOneSpectrum R)) ∉ S.powerset.filter Finset.Nonempty := by simp
  change ∑ T ∈ S.powerset, g T = _
  rw [hsplit, Finset.sum_insert hnot]
  have h0 : g ∅ = 1 := by simp [g]
  rw [h0, sum_powerset_nonempty_eq_sigma ord S g, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrec : ∀ T' ∈ (S.filter (ord.lt · p)).powerset,
      g (insert p T') =
        - ((if checkNow then if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0
            else f p) *
          if ValidChain (!checkNow) y (pfx ++ [p]) (decList ord T') then
            (-1 : M) ^ T'.card * ∏ q ∈ T', f q
          else 0) := by
    intro T' hT'
    have hgt : ∀ q ∈ T', ord.lt q p := fun q hq ↦
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hT' hq)).2
    have hpnot : p ∉ T' := fun hp ↦ lt_irrefl p (hgt p hp)
    simp only [g, decList_insert_of_gt ord hgt, validChain_cons, Finset.card_insert_of_notMem hpnot,
      Finset.prod_insert hpnot, pow_succ]
    cases checkNow
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, true_and]
      split_ifs <;> ring
    · by_cases hp : (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p])
      · simp only [hp, ↓reduceIte, true_and, Bool.not_true]
        split_ifs <;> ring
      · simp [hp]
  rw [Finset.sum_congr rfl hrec, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rfl

private lemma buchstabBoundarySum_rec_one {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M) :
    buchstabBoundarySum ord checkNow 1 S y pfx f =
      if checkNow then
        ∑ p ∈ S, if y (pfx ++ [p]) ≤ (Ideal.absNorm p.asIdeal : ℝ) then
          f p * ∏ q ∈ S.filter (ord.lt · p), (1 - f q) else 0
      else 0 := by
  classical
  let := ord
  have hsub : ∑ T ∈ S.powerset,
        (if hT : T.Nonempty then
          if T.card = 1 ∧ ValidBoundaryChain checkNow y pfx (decList ord T) then
            (∏ p ∈ T, f p) * ∏ q ∈ S.filter (ord.lt · (T.min' hT)), (1 - f q)
          else 0
        else 0) =
      ∑ T ∈ S.powerset.filter Finset.Nonempty,
        if hT : T.Nonempty then
          if T.card = 1 ∧ ValidBoundaryChain checkNow y pfx (decList ord T) then
            (∏ p ∈ T, f p) * ∏ q ∈ S.filter (ord.lt · (T.min' hT)), (1 - f q)
          else 0
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hne ↦ ?_
    have hnot : ¬ T.Nonempty := fun h ↦ hne (Finset.mem_filter.mpr ⟨hT, h⟩)
    simp [hnot]
  rw [buchstabBoundarySum]
  rw [hsub, sum_powerset_nonempty_eq_sigma ord S]
  have hinner : ∀ p ∈ S,
      (∑ T' ∈ (S.filter (ord.lt · p)).powerset,
        if hT : (insert p T').Nonempty then
          if (insert p T').card = 1 ∧ ValidBoundaryChain checkNow y pfx (decList ord (insert p T'))
          then (∏ q ∈ insert p T', f q) *
            ∏ q ∈ S.filter (ord.lt · ((insert p T').min' hT)), (1 - f q)
          else 0
        else 0) =
      if checkNow then
        if y (pfx ++ [p]) ≤ (Ideal.absNorm p.asIdeal : ℝ) then
          f p * ∏ q ∈ S.filter (ord.lt · p), (1 - f q) else 0
      else 0 := by
    intro p _
    rw [Finset.sum_eq_single ∅]
    · rw [decList_insert_of_gt ord (by simp : ∀ q ∈ (∅ : Finset _), ord.lt q p), decList_empty]
      simp only [Finset.insert_empty, Finset.singleton_nonempty, ↓reduceDIte, Finset.card_singleton,
        true_and, validBoundaryChain_singleton, Finset.prod_singleton, Finset.min'_singleton]
      cases checkNow <;> simp
    · intro T' hT' hne
      have hgt : ∀ q ∈ T', ord.lt q p := fun q hq ↦
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hT' hq)).2
      have hpnot : p ∉ T' := fun hp ↦ lt_irrefl p (hgt p hp)
      have hcard : (insert p T').card ≠ 1 := by
        rw [Finset.card_insert_of_notMem hpnot]
        exact Nat.ne_of_gt (Nat.succ_lt_succ (Finset.Nonempty.card_pos
          (Finset.ne_empty_iff_nonempty.mp hne)))
      simp [hcard]
    · simp
  rw [Finset.sum_congr rfl hinner]
  cases checkNow <;> simp

private lemma buchstabBoundarySum_rec_succ {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool) {n : ℕ} (hn : 1 ≤ n)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M) :
    buchstabBoundarySum ord checkNow (n + 1) S y pfx f =
      ∑ p ∈ S,
        (if checkNow then if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0
          else f p) *
          buchstabBoundarySum ord (!checkNow) n (S.filter (ord.lt · p)) y (pfx ++ [p]) f := by
  classical
  let := ord
  have hsub : ∑ T ∈ S.powerset,
        (if hT : T.Nonempty then
          if T.card = n + 1 ∧ ValidBoundaryChain checkNow y pfx (decList ord T) then
            (∏ p ∈ T, f p) * ∏ q ∈ S.filter (ord.lt · (T.min' hT)), (1 - f q)
          else 0
        else 0) =
      ∑ T ∈ S.powerset.filter Finset.Nonempty,
        if hT : T.Nonempty then
          if T.card = n + 1 ∧ ValidBoundaryChain checkNow y pfx (decList ord T) then
            (∏ p ∈ T, f p) * ∏ q ∈ S.filter (ord.lt · (T.min' hT)), (1 - f q)
          else 0
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hne ↦ ?_
    have hnot : ¬ T.Nonempty := fun h ↦ hne (Finset.mem_filter.mpr ⟨hT, h⟩)
    simp [hnot]
  rw [buchstabBoundarySum]
  rw [hsub, sum_powerset_nonempty_eq_sigma ord S]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [buchstabBoundarySum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  have hgt : ∀ q ∈ T', ord.lt q p := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_powerset.mp hT' hq)).2
  have hpnot : p ∉ T' := fun hp ↦ lt_irrefl p (hgt p hp)
  rcases T'.eq_empty_or_nonempty with rfl | hne'
  · simp [Nat.ne_of_gt hn]
  · have hmin : (insert p T').min' (Finset.insert_nonempty p T') = T'.min' hne' := by
      refine le_antisymm
        (Finset.min'_le (insert p T') (T'.min' hne')
          (Finset.mem_insert_of_mem (T'.min'_mem hne')))
        (Finset.le_min' (insert p T') (Finset.insert_nonempty p T') (T'.min' hne') fun q hq ↦ ?_)
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact (hgt _ (T'.min'_mem hne')).le
      · exact T'.min'_le q hq'
    have hfilt_eq : S.filter (ord.lt · (T'.min' hne')) =
        (S.filter (ord.lt · p)).filter (ord.lt · (T'.min' hne')) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hqS, hqm⟩ ↦ ⟨⟨hqS, hqm.trans (hgt _ (T'.min'_mem hne'))⟩, hqm⟩,
        fun ⟨⟨hqS, _⟩, hqm⟩ ↦ ⟨hqS, hqm⟩⟩
    obtain ⟨q₀, l₀, hdec⟩ : ∃ q₀ l₀, decList ord T' = q₀ :: l₀ := by
      have hlen : 0 < (decList ord T').length := by simp [hne'.card_pos]
      cases hdl : decList ord T' with
      | nil =>
          simp [hdl] at hlen
      | cons q₀ l₀ => exact ⟨q₀, l₀, rfl⟩
    simp only [Finset.insert_nonempty, ↓reduceDIte, hne', Finset.card_insert_of_notMem hpnot,
      Nat.succ_inj, decList_insert_of_gt ord hgt, hdec, validBoundaryChain_cons_cons,
      Finset.prod_insert hpnot, hmin, hfilt_eq]
    cases checkNow
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, true_and]
      split_ifs <;> ring
    · by_cases hp : (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p])
      · simp only [hp, ↓reduceIte, true_and, Bool.not_true]
        split_ifs <;> ring
      · simp [hp]

theorem buchstabBoundarySum_eq_zero_of_card_lt {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool) {n : ℕ}
    (S : Finset (HeightOneSpectrum R)) (hn : S.card < n)
    (y : List (HeightOneSpectrum R) → ℝ) (pfx : List (HeightOneSpectrum R))
    (f : HeightOneSpectrum R → M) :
    buchstabBoundarySum ord checkNow n S y pfx f = 0 := by
  classical
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have hcard : T.card ≠ n :=
    (Nat.lt_of_le_of_lt (Finset.card_le_card (Finset.mem_powerset.mp hT)) hn).ne
  simp [hcard]

theorem buchstabBoundarySum_eq_zero_of_parity_ne {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool) {n : ℕ}
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M)
    (hpar : n % 2 ≠ if checkNow then 1 else 0) :
    buchstabBoundarySum ord checkNow n S y pfx f = 0 := by
  classical
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  split_ifs with hT hc
  · exfalso
    have hp := validBoundaryChain_parity hc.2
    rw [length_decList, hc.1] at hp
    exact hpar hp
  · rfl
  · rfl

private lemma prod_one_sub_step {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M)
    (hS : S.Nonempty)
    (ih : ∀ p ∈ S,
      ∏ q ∈ S.filter (ord.lt · p), (1 - f q) =
        buchstabWeightSum ord (!checkNow) (S.filter (ord.lt · p)) y (pfx ++ [p]) f +
          (if !checkNow then (-1 : M) else 1) *
            ∑ n ∈ Finset.Icc 1 (S.card - 1),
              buchstabBoundarySum ord (!checkNow) n (S.filter (ord.lt · p)) y (pfx ++ [p]) f) :
    ∏ p ∈ S, (1 - f p) =
      buchstabWeightSum ord checkNow S y pfx f +
        (if checkNow then (-1 : M) else 1) *
          ∑ n ∈ Finset.Icc 1 S.card, buchstabBoundarySum ord checkNow n S y pfx f := by
  let := ord
  have hIcc : Finset.Icc 1 S.card = insert 1 (Finset.Icc 2 S.card) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    have hpos := hS.card_pos
    omega
  have hshift : ∑ n ∈ Finset.Icc 2 S.card, buchstabBoundarySum ord checkNow n S y pfx f =
      ∑ n ∈ Finset.Icc 1 (S.card - 1),
        buchstabBoundarySum ord checkNow (n + 1) S y pfx f := by
    refine Finset.sum_nbij' (· - 1) (· + 1)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨by simp at hn; omega, by simp at hn; omega⟩)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨by simp at hn; omega, by simp at hn; omega⟩)
      (fun n hn ↦ by
        simp only [Finset.mem_Icc] at hn
        omega)
      (fun _ _ ↦ by omega)
      (fun n hn ↦ by
        simp only [Finset.mem_Icc] at hn
        rw [Nat.sub_add_cancel (by omega)])
  have hstep : ∀ n ∈ Finset.Icc 1 (S.card - 1),
      buchstabBoundarySum ord checkNow (n + 1) S y pfx f =
        ∑ p ∈ S,
          (if checkNow then if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0
            else f p) *
            buchstabBoundarySum ord (!checkNow) n (S.filter (ord.lt · p)) y (pfx ++ [p]) f :=
    fun n hn ↦ buchstabBoundarySum_rec_succ ord checkNow (Finset.mem_Icc.mp hn).1 S y pfx f
  rw [Finset.prod_one_sub_ordered S f, buchstabWeightSum_rec ord checkNow S y pfx f,
    hIcc, Finset.sum_insert (by simp), hshift, Finset.sum_congr rfl hstep, Finset.sum_comm,
    buchstabBoundarySum_rec_one ord checkNow S y pfx f]
  cases checkNow
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul, zero_add]
    have hsum : ∑ p ∈ S, f p * ∏ q ∈ S.filter (ord.lt · p), (1 - f q) =
        ∑ p ∈ S, f p *
          (buchstabWeightSum ord true (S.filter (ord.lt · p)) y (pfx ++ [p]) f -
            ∑ n ∈ Finset.Icc 1 (S.card - 1),
              buchstabBoundarySum ord true n (S.filter (ord.lt · p)) y (pfx ++ [p]) f) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ih p hp]
      simp only [Bool.not_false, ↓reduceIte, neg_one_mul]
      ring
    rw [hsum]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  · simp only [Bool.not_true, ↓reduceIte, neg_one_mul]
    have hsplit_p : ∑ p ∈ S, f p * ∏ q ∈ S.filter (ord.lt · p), (1 - f q) =
        (∑ p ∈ S,
          (if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0) *
            ∏ q ∈ S.filter (ord.lt · p), (1 - f q)) +
        (∑ p ∈ S, if y (pfx ++ [p]) ≤ (Ideal.absNorm p.asIdeal : ℝ) then
          f p * ∏ q ∈ S.filter (ord.lt · p), (1 - f q) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p])
      · simp [hp, not_le_of_gt hp]
      · simp [hp, le_of_not_gt hp]
    have hrew : (∑ p ∈ S,
          (if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0) *
            ∏ q ∈ S.filter (ord.lt · p), (1 - f q)) =
        (∑ p ∈ S,
          (if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0) *
            buchstabWeightSum ord false (S.filter (ord.lt · p)) y (pfx ++ [p]) f) +
        ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 (S.card - 1),
          (if (Ideal.absNorm p.asIdeal : ℝ) < y (pfx ++ [p]) then f p else 0) *
            buchstabBoundarySum ord false n (S.filter (ord.lt · p)) y (pfx ++ [p]) f := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ih p hp]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul, Finset.mul_sum, mul_add]
    rw [hsplit_p, hrew]
    ring

/-- Master algebraic Buchstab identity over any commutative ring `M` (`checkNow = true` gives
upper subtraction, `checkNow = false` gives lower addition). -/
theorem prod_one_sub_eq_buchstabWeightSum {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (checkNow : Bool)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) (f : HeightOneSpectrum R → M) :
    ∏ p ∈ S, (1 - f p) =
      buchstabWeightSum ord checkNow S y pfx f +
        (if checkNow then (-1 : M) else 1) *
          ∑ n ∈ Finset.Icc 1 S.card, buchstabBoundarySum ord checkNow n S y pfx f := by
  classical
  let := ord
  suffices h : ∀ k : ℕ, S.card ≤ k → ∀ checkNow pfx,
      ∏ p ∈ S, (1 - f p) =
        buchstabWeightSum ord checkNow S y pfx f +
          (if checkNow then (-1 : M) else 1) *
            ∑ n ∈ Finset.Icc 1 S.card, buchstabBoundarySum ord checkNow n S y pfx f from
    h S.card le_rfl checkNow pfx
  intro k
  induction k generalizing S with
  | zero =>
      intro hk checkNow pfx
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      subst hS
      simp [buchstabWeightSum]
  | succ k ih =>
      intro hk checkNow pfx
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp [buchstabWeightSum]
      refine prod_one_sub_step ord checkNow S y pfx f hne fun p hp ↦ ?_
      have hlt : (S.filter (ord.lt · p)).card < S.card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦
          lt_irrefl p (Finset.mem_filter.mp (hsub hp)).2⟩
      rw [ih (S.filter (ord.lt · p)) (Nat.le_of_lt_succ (hlt.trans_le hk)) (!checkNow) (pfx ++ [p])]
      congr 2
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_sub_one_of_lt hlt)) ?_
      intro n hn hn'
      rw [Finset.mem_Icc] at hn hn'
      exact buchstabBoundarySum_eq_zero_of_card_lt ord (!checkNow) _
        (lt_of_not_ge fun hle ↦ hn' ⟨hn.1, hle⟩) y (pfx ++ [p]) f

theorem buchstabBoundarySum_nonneg (ord : LinearOrder (HeightOneSpectrum R))
    (checkNow : Bool) (n : ℕ) (S : Finset (HeightOneSpectrum R))
    (y : List (HeightOneSpectrum R) → ℝ) (pfx : List (HeightOneSpectrum R))
    {f : HeightOneSpectrum R → ℝ} (hf0 : ∀ p ∈ S, 0 ≤ f p) (hf1 : ∀ p ∈ S, f p ≤ 1) :
    0 ≤ buchstabBoundarySum ord checkNow n S y pfx f := by
  classical
  refine Finset.sum_nonneg fun T hT ↦ ?_
  split_ifs with hTne _
  · refine mul_nonneg ?_ ?_
    · exact Finset.prod_nonneg fun p hp ↦ hf0 p (Finset.mem_powerset.mp hT hp)
    · exact Finset.prod_nonneg fun q hq ↦ sub_nonneg.mpr (hf1 q (Finset.mem_filter.mp hq).1)
  · exact le_rfl
  · exact le_rfl

theorem buchstabWeightSum_false_le_prod_one_sub (ord : LinearOrder (HeightOneSpectrum R))
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) {f : HeightOneSpectrum R → ℝ}
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hf1 : ∀ p ∈ S, f p ≤ 1) :
    buchstabWeightSum ord false S y pfx f ≤ ∏ p ∈ S, (1 - f p) := by
  rw [prod_one_sub_eq_buchstabWeightSum ord false S y pfx f]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun n _ ↦ buchstabBoundarySum_nonneg ord false n S y pfx hf0 hf1

theorem prod_one_sub_le_buchstabWeightSum_true (ord : LinearOrder (HeightOneSpectrum R))
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (pfx : List (HeightOneSpectrum R)) {f : HeightOneSpectrum R → ℝ}
    (hf0 : ∀ p ∈ S, 0 ≤ f p) (hf1 : ∀ p ∈ S, f p ≤ 1) :
    ∏ p ∈ S, (1 - f p) ≤ buchstabWeightSum ord true S y pfx f := by
  rw [prod_one_sub_eq_buchstabWeightSum ord true S y pfx f]
  simp only [↓reduceIte, neg_one_mul]
  exact sub_le_self _ (Finset.sum_nonneg fun n _ ↦
    buchstabBoundarySum_nonneg ord true n S y pfx hf0 hf1)

end BuchstabAlgebra

section RosserWeights

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open Classical in
/-- Combinatorial Rosser–Buchstab sieve weight `λ_d^±` ([Zaman2015], p. 9 eq. `(2.7)`), supported
on `d ∣ ∏ p ∈ S, p.asIdeal` with `ValidChain isUpper y [] (decList ord ...)`. -/
@[expose] noncomputable def rosserWeight (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R))
    (y : List (HeightOneSpectrum R) → ℝ) (d : Ideal R) : ℤ :=
  if d ∈ idealDivisors (∏ p ∈ S, p.asIdeal) ∧
      ValidChain isUpper y [] (decList ord (S.filter fun p ↦ p.asIdeal ∣ d)) then
    moebius d
  else 0

theorem abs_rosserWeight_le_one (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R))
    (y : List (HeightOneSpectrum R) → ℝ) (d : Ideal R) :
    |rosserWeight ord isUpper S y d| ≤ 1 := by
  classical
  rw [rosserWeight]
  split_ifs
  · exact abs_moebius_le_one d
  · norm_num

theorem rosserWeight_eq_zero_of_not_dvd (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R))
    (y : List (HeightOneSpectrum R) → ℝ) {d : Ideal R}
    (hd : ¬ d ∣ ∏ p ∈ S, p.asIdeal) :
    rosserWeight ord isUpper S y d = 0 := by
  classical
  rw [rosserWeight, ite_eq_right]
  intro ⟨hmem, _⟩
  exact absurd ((mem_idealDivisors (prod_prime_ne_bot S)).mp hmem) hd

@[simp]
theorem rosserWeight_top (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R))
    (y : List (HeightOneSpectrum R) → ℝ) :
    rosserWeight ord isUpper S y ⊤ = 1 := by
  classical
  have hmem : (⊤ : Ideal R) ∈ idealDivisors (∏ p ∈ S, p.asIdeal) := by
    rw [mem_idealDivisors (prod_prime_ne_bot S), ← Ideal.one_eq_top]
    exact one_dvd _
  have hfilt : S.filter (fun p ↦ p.asIdeal ∣ (⊤ : Ideal R)) = ∅ := by
    ext p
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hdvd
    exact p.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hdvd))
  have hcond : (⊤ : Ideal R) ∈ idealDivisors (∏ p ∈ S, p.asIdeal) ∧
      ValidChain isUpper y [] (decList ord (S.filter fun p ↦ p.asIdeal ∣ (⊤ : Ideal R))) :=
    ⟨hmem, by simp [hfilt]⟩
  rw [rosserWeight, ite_eq_left hcond, ← Ideal.one_eq_top, moebius_one]

open Classical in
theorem rosserWeight_prod_prime (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) {S T : Finset (HeightOneSpectrum R)} (hTS : T ⊆ S)
    (y : List (HeightOneSpectrum R) → ℝ) :
    rosserWeight ord isUpper S y (∏ p ∈ T, p.asIdeal) =
      if ValidChain isUpper y [] (decList ord T) then (-1 : ℤ) ^ T.card else 0 := by
  have hfilt : S.filter (fun p ↦ p.asIdeal ∣ ∏ q ∈ T, q.asIdeal) = T := by
    ext p
    simp only [Finset.mem_filter, prime_dvd_prod_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hTS h, h⟩⟩
  have hmem : (∏ p ∈ T, p.asIdeal) ∈ idealDivisors (∏ p ∈ S, p.asIdeal) :=
    (mem_idealDivisors (prod_prime_ne_bot S)).mpr (Finset.prod_dvd_prod_of_subset _ _ _ hTS)
  rw [rosserWeight, hfilt]
  by_cases hval : ValidChain isUpper y [] (decList ord T)
  · rw [ite_eq_left ⟨hmem, hval⟩, ite_eq_left hval, moebius_prod_prime]
  · rw [ite_eq_right (fun h ↦ hval h.2), ite_eq_right hval]

theorem sum_idealDivisors_rosserWeight_mul {M : Type*} [CommRing M]
    (ord : LinearOrder (HeightOneSpectrum R)) (isUpper : Bool)
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (f : Ideal R → M) (hf_top : f ⊤ = 1)
    (hf_mul : ∀ {I J : Ideal R}, IsCoprime I J → f (I * J) = f I * f J) :
    ∑ d ∈ idealDivisors (∏ p ∈ S, p.asIdeal), (rosserWeight ord isUpper S y d : M) * f d =
      buchstabWeightSum ord isUpper S y [] (fun p ↦ f p.asIdeal) := by
  classical
  have hf_prod : ∀ T : Finset (HeightOneSpectrum R),
      f (∏ p ∈ T, p.asIdeal) = ∏ p ∈ T, f p.asIdeal := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hf_top
    | insert p t hpt ih =>
        rw [Finset.prod_insert hpt, Finset.prod_insert hpt, hf_mul, ih]
        exact IsCoprime.prod_right fun q hqt ↦
          HeightOneSpectrum.isCoprime_of_ne p q (fun h ↦ hpt (h ▸ hqt))
  rw [sum_idealDivisors_prod_prime, buchstabWeightSum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [rosserWeight_prod_prime ord isUpper (Finset.mem_powerset.mp hT) y, hf_prod]
  split_ifs <;> simp

private lemma idealDivisors_sup_eq_inter {n P : Ideal R} (hn : n ≠ ⊥) (hP : P ≠ ⊥) :
    idealDivisors (n ⊔ P) = idealDivisors n ∩ idealDivisors P := by
  have hsup : n ⊔ P ≠ ⊥ := fun h ↦ hn (bot_unique (h ▸ le_sup_left))
  ext d
  simp only [mem_idealDivisors hsup, Finset.mem_inter, mem_idealDivisors hn, mem_idealDivisors hP,
    Ideal.dvd_iff_le, sup_le_iff]

theorem sum_idealDivisors_rosserWeight_eq_sup (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R))
    (y : List (HeightOneSpectrum R) → ℝ) {n : Ideal R} (hn : n ≠ ⊥) :
    ∑ d ∈ idealDivisors n, rosserWeight ord isUpper S y d =
      ∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), rosserWeight ord isUpper S y d := by
  rw [idealDivisors_sup_eq_inter hn (prod_prime_ne_bot S)]
  symm
  refine Finset.sum_subset Finset.inter_subset_left fun d hd hdint ↦ ?_
  refine rosserWeight_eq_zero_of_not_dvd ord isUpper S y fun hdvd ↦ hdint ?_
  exact Finset.mem_inter.mpr ⟨hd, (mem_idealDivisors (prod_prime_ne_bot S)).mpr hdvd⟩

open Classical in
omit [IsDedekindDomain R] in
private lemma indicator_dvd_mul_of_isCoprime {k I J : Ideal R} (hIJ : IsCoprime I J) :
    (if I * J ∣ k then (1 : ℝ) else 0) =
      (if I ∣ k then 1 else 0) * (if J ∣ k then 1 else 0) := by
  by_cases hI : I ∣ k <;> by_cases hJ : J ∣ k
  · rw [ite_eq_left hI, ite_eq_left hJ, ite_eq_left (hIJ.mul_dvd hI hJ), mul_one]
  · rw [ite_eq_left hI, ite_eq_right hJ,
      ite_eq_right (fun h ↦ hJ ((dvd_mul_left J I).trans h)), mul_zero]
  · rw [ite_eq_right hI, ite_eq_left hJ,
      ite_eq_right (fun h ↦ hI ((dvd_mul_right I J).trans h)), zero_mul]
  · rw [ite_eq_right hI, ite_eq_right hJ,
      ite_eq_right (fun h ↦ hI ((dvd_mul_right I J).trans h)), mul_zero]

open Classical in
private lemma sum_idealDivisors_sup_rosserWeight_eq_buchstab
    (ord : LinearOrder (HeightOneSpectrum R)) (isUpper : Bool) (S : Finset (HeightOneSpectrum R))
    (y : List (HeightOneSpectrum R) → ℝ) {n : Ideal R} (hn : n ≠ ⊥) :
    (∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), (rosserWeight ord isUpper S y d : ℝ)) =
      buchstabWeightSum ord isUpper S y [] (fun p ↦ if p.asIdeal ∣ n then (1 : ℝ) else 0) := by
  let f : Ideal R → ℝ := fun d ↦ if d ∣ n then 1 else 0
  have hf_top : f ⊤ = 1 := by simp [f]
  have hsum := sum_idealDivisors_rosserWeight_mul ord isUpper S y f hf_top
    (fun hIJ ↦ indicator_dvd_mul_of_isCoprime hIJ)
  rw [← hsum, idealDivisors_sup_eq_inter hn (prod_prime_ne_bot S)]
  have hsub : idealDivisors n ∩ idealDivisors (∏ p ∈ S, p.asIdeal) ⊆
      idealDivisors (∏ p ∈ S, p.asIdeal) := Finset.inter_subset_right
  calc
    ∑ d ∈ idealDivisors n ∩ idealDivisors (∏ p ∈ S, p.asIdeal),
        (rosserWeight ord isUpper S y d : ℝ)
      = ∑ d ∈ idealDivisors n ∩ idealDivisors (∏ p ∈ S, p.asIdeal),
          (rosserWeight ord isUpper S y d : ℝ) * f d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_n : d ∣ n := (mem_idealDivisors hn).mp (Finset.mem_inter.mp hd).1
        simp [f, hd_n]
    _ = ∑ d ∈ idealDivisors (∏ p ∈ S, p.asIdeal),
          (rosserWeight ord isUpper S y d : ℝ) * f d := by
        refine Finset.sum_subset hsub fun d hd hdint ↦ ?_
        have hnd : ¬ d ∣ n :=
          fun h ↦ hdint (Finset.mem_inter.mpr ⟨(mem_idealDivisors hn).mpr h, hd⟩)
        simp [f, hnd]

open Classical in
private lemma sum_idealDivisors_moebius_sup_eq_prod (S : Finset (HeightOneSpectrum R))
    {n : Ideal R} (hn : n ≠ ⊥) :
    (∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), (moebius d : ℝ)) =
      ∏ p ∈ S, (1 - if p.asIdeal ∣ n then (1 : ℝ) else 0) := by
  have hsup : n ⊔ ∏ p ∈ S, p.asIdeal ≠ ⊥ := fun h ↦ hn (bot_unique (h ▸ le_sup_left))
  rw [← Int.cast_sum, sum_idealDivisors_moebius hsup]
  by_cases hcop : IsCoprime n (∏ p ∈ S, p.asIdeal)
  · have htop : n ⊔ ∏ p ∈ S, p.asIdeal = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
    have hnd : ∀ p ∈ S, ¬ p.asIdeal ∣ n := isCoprime_prod_prime_iff.mp hcop
    rw [ite_eq_left htop, Int.cast_one, Finset.prod_eq_one]
    intro p hp
    simp [hnd p hp]
  · have hntop : n ⊔ ∏ p ∈ S, p.asIdeal ≠ ⊤ := mt Ideal.isCoprime_iff_sup_eq.mpr hcop
    obtain ⟨p, hpS, hpdvd⟩ : ∃ p ∈ S, p.asIdeal ∣ n := by
      by_contra! hall
      exact hcop (isCoprime_prod_prime_iff.mpr hall)
    rw [ite_eq_right hntop, Int.cast_zero, Finset.prod_eq_zero hpS]
    simp [hpdvd]

open Classical in
private lemma sum_idealDivisors_rosserWeight_and_moebius (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    {n : Ideal R} (hn : n ≠ ⊥) :
    (∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), (rosserWeight ord isUpper S y d : ℝ)) =
        buchstabWeightSum ord isUpper S y [] (fun p ↦ if p.asIdeal ∣ n then (1 : ℝ) else 0) ∧
      (∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), (moebius d : ℝ)) =
        ∏ p ∈ S, (1 - if p.asIdeal ∣ n then (1 : ℝ) else 0) ∧
      ∀ p : HeightOneSpectrum R,
        0 ≤ (if p.asIdeal ∣ n then (1 : ℝ) else 0) ∧
          (if p.asIdeal ∣ n then (1 : ℝ) else 0) ≤ 1 :=
  ⟨sum_idealDivisors_sup_rosserWeight_eq_buchstab ord isUpper S y hn,
    sum_idealDivisors_moebius_sup_eq_prod S hn, fun _ ↦ by split_ifs <;> norm_num⟩

/-- `(2.3)` lower inequality ([Zaman2015], p. 8, corrected to divisors of `(n, P(z))`). -/
theorem sum_idealDivisors_rosserWeight_le_moebius (ord : LinearOrder (HeightOneSpectrum R))
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    {n : Ideal R} (hn : n ≠ ⊥) :
    ∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), rosserWeight ord false S y d ≤
      ∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), moebius d := by
  classical
  obtain ⟨hw, hm, h01⟩ := sum_idealDivisors_rosserWeight_and_moebius ord false S y hn
  rw [← Int.cast_le (R := ℝ), Int.cast_sum, Int.cast_sum, hw, hm]
  exact buchstabWeightSum_false_le_prod_one_sub ord S y []
    (fun p _ ↦ (h01 p).1) (fun p _ ↦ (h01 p).2)

/-- `(2.3)` upper inequality ([Zaman2015], p. 8, corrected to divisors of `(n, P(z))`). -/
theorem sum_idealDivisors_moebius_le_rosserWeight (ord : LinearOrder (HeightOneSpectrum R))
    (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    {n : Ideal R} (hn : n ≠ ⊥) :
    ∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), moebius d ≤
      ∑ d ∈ idealDivisors (n ⊔ ∏ p ∈ S, p.asIdeal), rosserWeight ord true S y d := by
  classical
  obtain ⟨hw, hm, h01⟩ := sum_idealDivisors_rosserWeight_and_moebius ord true S y hn
  rw [← Int.cast_le (R := ℝ), Int.cast_sum, Int.cast_sum, hw, hm]
  exact prod_one_sub_le_buchstabWeightSum_true ord S y []
    (fun p _ ↦ (h01 p).1) (fun p _ ↦ (h01 p).2)

end RosserWeights

section IdealSieve

/-- Bundled data for Zaman's number-field sieve ([Zaman2015], §2.1, p. 7):
a non-negative summable sequence `weights` on nonzero ideals, a set of sifting primes `primes`,
a main mass `totalMass` (`X`), and a coprime-multiplicative density `density` (`g`) satisfying
`0 ≤ g(p) < 1` for `p ∈ primes`. -/
structure IdealSieve (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R] where
  /-- Weights `a_n` indexed by nonzero integral ideals `n`. -/
  weights : {I : Ideal R // I ≠ ⊥} → ℝ
  /-- Non-negativity of `a_n`. -/
  weights_nonneg : ∀ I, 0 ≤ weights I
  /-- Convergence of `|A| := ∑_n a_n`. -/
  weights_summable : Summable weights
  /-- Set of sifting height-one prime ideals `P`. -/
  primes : Set (HeightOneSpectrum R)
  /-- Main-term scale `X`. -/
  totalMass : ℝ
  /-- Multiplicative density function `g(d)`. -/
  density : Ideal R → ℝ
  /-- `g((1)) = 1`. -/
  density_top : density ⊤ = 1
  /-- Multiplicativity of `g` on coprime ideals. -/
  density_mul_of_isCoprime :
    ∀ {I J : Ideal R}, IsCoprime I J → density (I * J) = density I * density J
  /-- Local densities satisfy `0 ≤ g(p)` on `P`. -/
  density_nonneg_prime : ∀ p ∈ primes, 0 ≤ density p.asIdeal
  /-- Local densities satisfy `g(p) < 1` on `P`. -/
  density_lt_one_prime : ∀ p ∈ primes, density p.asIdeal < 1

namespace IdealSieve

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
variable (s : IdealSieve R)

open Classical in
/-- Finite set `{p ∈ P | N p < z}` of sifting prime ideals below norm `z`. -/
noncomputable def primesFinset (z : ℝ) : Finset (HeightOneSpectrum R) :=
  let B : ℕ := Nat.ceil (max z 0)
  let hfin : {p : HeightOneSpectrum R |
      p ∈ s.primes ∧ (Ideal.absNorm p.asIdeal : ℝ) < z}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B).subset fun p ⟨_, hpz⟩ ↦ by
      exact_mod_cast (hpz.le.trans (le_max_left z 0)).trans (Nat.le_ceil _)
  hfin.toFinset

@[simp]
theorem mem_primesFinset {z : ℝ} {p : HeightOneSpectrum R} :
    p ∈ s.primesFinset z ↔ p ∈ s.primes ∧ (Ideal.absNorm p.asIdeal : ℝ) < z := by
  classical
  simp [primesFinset]

/-- Finite set `{p ∈ P | p < m}` under a norm-respecting total order `ord`. -/
noncomputable def primesBelow (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) : Finset (HeightOneSpectrum R) :=
  (s.primesFinset (Ideal.absNorm m.asIdeal + 1)).filter (ord.ord.lt · m)

@[simp]
theorem mem_primesBelow (ord : NormPrimeOrder R) {m p : HeightOneSpectrum R} :
    p ∈ s.primesBelow ord m ↔ p ∈ s.primes ∧ ord.ord.lt p m := by
  rw [primesBelow, Finset.mem_filter, mem_primesFinset]
  constructor
  · rintro ⟨⟨hp, _⟩, hlt⟩
    exact ⟨hp, hlt⟩
  · rintro ⟨hp, hlt⟩
    have hle : (Ideal.absNorm p.asIdeal : ℝ) ≤ Ideal.absNorm m.asIdeal := by
      exact_mod_cast ord.absNorm_le_of_lt hlt
    exact ⟨⟨hp, hle.trans_lt (lt_add_one _)⟩, hlt⟩

/-- Sifting modulus `P(z) = ∏_{p ∈ P, N p < z} p`. -/
@[expose] noncomputable def prodPrimes (z : ℝ) : Ideal R :=
  ∏ p ∈ s.primesFinset z, p.asIdeal

/-- Sifting modulus `P(m) = ∏_{p ∈ P, p < m} p` for a prime `m`. -/
@[expose] noncomputable def prodPrimesBelow (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) : Ideal R :=
  ∏ p ∈ s.primesBelow ord m, p.asIdeal

/-- Euler product factor `V(z) = ∏_{p ∈ P, N p < z} (1 - g(p))`. -/
@[expose] noncomputable def prodFactor (z : ℝ) : ℝ :=
  ∏ p ∈ s.primesFinset z, (1 - s.density p.asIdeal)

/-- Prime-indexed Euler product factor `V(m) = ∏_{p ∈ P, p < m} (1 - g(p))`. -/
@[expose] noncomputable def prodFactorBelow (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) : ℝ :=
  ∏ p ∈ s.primesBelow ord m, (1 - s.density p.asIdeal)

open Classical in
/-- Subsum `|A_d| = ∑_{d ∣ n} a_n`. -/
@[expose] noncomputable def multSum (d : Ideal R) : ℝ :=
  ∑' n : {I : Ideal R // I ≠ ⊥}, if d ∣ n.val then s.weights n else 0

/-- Remainder `r_d = |A_d| - g(d) X`. -/
@[expose] noncomputable def rem (d : Ideal R) : ℝ :=
  s.multSum d - s.density d * s.totalMass

open Classical in
/-- Sifted sum `S(A, z) = ∑_{(n, P(z)) = 1} a_n`. -/
@[expose] noncomputable def siftedSum (z : ℝ) : ℝ :=
  ∑' n : {I : Ideal R // I ≠ ⊥}, if IsCoprime n.val (s.prodPrimes z) then s.weights n else 0

open Classical in
/-- Prime-indexed sifted sum `S(A, m) = ∑_{(n, P(m)) = 1} a_n`. -/
@[expose] noncomputable def siftedSumBelow (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) : ℝ :=
  ∑' n : {I : Ideal R // I ≠ ⊥},
    if IsCoprime n.val (s.prodPrimesBelow ord m) then s.weights n else 0

open Classical in
/-- Subsequence `A_d` obtained by restricting `weights` to multiples `d ∣ n`. -/
noncomputable def subsequence (d : Ideal R) : IdealSieve R where
  weights n := if d ∣ n.val then s.weights n else 0
  weights_nonneg n := by
    split_ifs
    · exact s.weights_nonneg n
    · exact le_rfl
  weights_summable := by
    exact s.weights_summable.of_nonneg_of_le
      (fun n ↦ by
        split_ifs
        · exact s.weights_nonneg n
        · exact le_rfl)
      (fun n ↦ by
        split_ifs
        · exact le_rfl
        · exact s.weights_nonneg n)
  primes := s.primes
  totalMass := s.density d * s.totalMass
  density := s.density
  density_top := s.density_top
  density_mul_of_isCoprime h := s.density_mul_of_isCoprime h
  density_nonneg_prime := s.density_nonneg_prime
  density_lt_one_prime := s.density_lt_one_prime

@[simp]
theorem subsequence_primes (d : Ideal R) : (s.subsequence d).primes = s.primes := by
  rw [subsequence]

@[simp]
theorem subsequence_primesFinset (d : Ideal R) (z : ℝ) :
    (s.subsequence d).primesFinset z = s.primesFinset z := by
  ext p
  simp [mem_primesFinset]

@[simp]
theorem subsequence_prodPrimesBelow (d : Ideal R) (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) :
    (s.subsequence d).prodPrimesBelow ord m = s.prodPrimesBelow ord m := by
  simp [prodPrimesBelow, primesBelow]

/-- Sieve approximation `S^Λ(A, z) = ∑_{d ∣ P(z)} λ_d |A_d|`. -/
@[expose] noncomputable def weightedSiftSum (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) : ℝ :=
  ∑ d ∈ idealDivisors (s.prodPrimes z),
    (rosserWeight ord.ord isUpper (s.primesFinset z) y d : ℝ) * s.multSum d

/-- Main-term sieve factor `V^±(D, z) = ∑_{d ∣ P(z)} λ_d^± g(d)`. -/
@[expose] noncomputable def mainWeightSum (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) : ℝ :=
  ∑ d ∈ idealDivisors (s.prodPrimes z),
    (rosserWeight ord.ord isUpper (s.primesFinset z) y d : ℝ) * s.density d

/-- Remainder sieve sum `R^±(D, z) = ∑_{d ∣ P(z)} λ_d^± r_d`. -/
@[expose] noncomputable def remainderWeightSum (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) : ℝ :=
  ∑ d ∈ idealDivisors (s.prodPrimes z),
    (rosserWeight ord.ord isUpper (s.primesFinset z) y d : ℝ) * s.rem d

open Classical in
/-- `(2.10)` ([Zaman2015], p. 9): `n`-th Buchstab error term `S_n(A, z)` for `S(A, z)`. -/
noncomputable def siftSumTerm (ord : NormPrimeOrder R)
    (isUpper : Bool) (n : ℕ) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) : ℝ :=
  ∑' k : {I : Ideal R // I ≠ ⊥},
    s.weights k *
      buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
        (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0)

/-- `(2.13)` ([Zaman2015], p. 9): `n`-th Buchstab error term `V_n(z)` for `V(z)`. -/
noncomputable def siftFactorTerm (ord : NormPrimeOrder R)
    (isUpper : Bool) (n : ℕ) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) : ℝ :=
  buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y [] (fun p ↦ s.density p.asIdeal)

theorem prodFactor_pos (z : ℝ) : 0 < s.prodFactor z := by
  refine Finset.prod_pos fun p hp ↦ ?_
  exact sub_pos.mpr (s.density_lt_one_prime p (s.mem_primesFinset.mp hp).1)

theorem prodFactor_le_one (z : ℝ) : s.prodFactor z ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · exact sub_nonneg.mpr (s.density_lt_one_prime p (s.mem_primesFinset.mp hp).1).le
  · exact sub_le_self _ (s.density_nonneg_prime p (s.mem_primesFinset.mp hp).1)

theorem prodFactorBelow_pos (ord : NormPrimeOrder R) (m : HeightOneSpectrum R) :
    0 < s.prodFactorBelow ord m := by
  refine Finset.prod_pos fun p hp ↦ ?_
  exact sub_pos.mpr (s.density_lt_one_prime p ((s.mem_primesBelow ord).mp hp).1)

theorem prodFactorBelow_le_one (ord : NormPrimeOrder R) (m : HeightOneSpectrum R) :
    s.prodFactorBelow ord m ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · exact sub_nonneg.mpr (s.density_lt_one_prime p ((s.mem_primesBelow ord).mp hp).1).le
  · exact sub_le_self _ (s.density_nonneg_prime p ((s.mem_primesBelow ord).mp hp).1)

/-- `(2.6)` ([Zaman2015], p. 9): `P(N m) ∣ P(m)`. -/
theorem prodPrimes_absNorm_dvd_prodPrimesBelow (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) :
    s.prodPrimes (Ideal.absNorm m.asIdeal) ∣ s.prodPrimesBelow ord m := by
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
  rw [s.mem_primesFinset] at hp
  exact (s.mem_primesBelow ord).mpr ⟨hp.1, ord.lt_of_absNorm_lt hp.2⟩

/-- `(2.6)` ([Zaman2015], p. 9): `V(m) ≤ V(N m)`. -/
theorem prodFactorBelow_le_prodFactor_absNorm (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) :
    s.prodFactorBelow ord m ≤ s.prodFactor (Ideal.absNorm m.asIdeal) := by
  classical
  have hsub : s.primesFinset (Ideal.absNorm m.asIdeal) ⊆ s.primesBelow ord m := fun p hp ↦ by
    rw [s.mem_primesFinset] at hp
    exact (s.mem_primesBelow ord).mpr ⟨hp.1, ord.lt_of_absNorm_lt hp.2⟩
  rw [prodFactor, prodFactorBelow, ← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left (s.prodFactor_pos _).le (Finset.prod_le_one₀ ?_ ?_)
  · intro p hp
    exact sub_nonneg.mpr
      (s.density_lt_one_prime p ((s.mem_primesBelow ord).mp (Finset.sdiff_subset hp)).1).le
  · intro p hp
    exact sub_le_self _
      (s.density_nonneg_prime p ((s.mem_primesBelow ord).mp (Finset.sdiff_subset hp)).1)

/-- `(2.6)` ([Zaman2015], p. 9): `S(A, m) ≤ S(A, N m)`. -/
theorem siftedSumBelow_le_siftedSum_absNorm (ord : NormPrimeOrder R)
    (m : HeightOneSpectrum R) :
    s.siftedSumBelow ord m ≤ s.siftedSum (Ideal.absNorm m.asIdeal) := by
  classical
  have hsub : s.primesFinset (Ideal.absNorm m.asIdeal) ⊆ s.primesBelow ord m := fun p hp ↦ by
    rw [s.mem_primesFinset] at hp
    exact (s.mem_primesBelow ord).mpr ⟨hp.1, ord.lt_of_absNorm_lt hp.2⟩
  refine (s.weights_summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> simp [s.weights_nonneg])
    (fun _ ↦ by split_ifs <;> simp [s.weights_nonneg])).tsum_le_tsum (fun n ↦ ?_) ?_
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      apply h2
      rw [prodPrimes, isCoprime_prod_prime_iff]
      intro p hp
      exact (isCoprime_prod_prime_iff.mp h1) p (hsub hp)
    · exact s.weights_nonneg n
    · exact le_rfl
  · exact s.weights_summable.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> simp [s.weights_nonneg])
      (fun _ ↦ by split_ifs <;> simp [s.weights_nonneg])

theorem weightedSiftSum_eq_main_add_rem (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    s.weightedSiftSum ord isUpper z y =
      s.totalMass * s.mainWeightSum ord isUpper z y + s.remainderWeightSum ord isUpper z y := by
  rw [weightedSiftSum, mainWeightSum, remainderWeightSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [rem]
  ring

private lemma summable_weights_ite (P : {I : Ideal R // I ≠ ⊥} → Prop) [DecidablePred P] :
    Summable fun n : {I : Ideal R // I ≠ ⊥} ↦ if P n then s.weights n else 0 :=
  s.weights_summable.of_nonneg_of_le
    (fun n ↦ by
      split_ifs
      · exact s.weights_nonneg n
      · exact le_rfl)
    (fun n ↦ by
      split_ifs
      · exact le_rfl
      · exact s.weights_nonneg n)

private lemma summable_weights_mul_bdd {f : {I : Ideal R // I ≠ ⊥} → ℝ}
    {C : ℝ} (hC : ∀ n, |f n| ≤ C) :
    Summable fun n : {I : Ideal R // I ≠ ⊥} ↦ s.weights n * f n := by
  refine (s.weights_summable.mul_left C).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (s.weights_nonneg n), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC n) (s.weights_nonneg n)

open Classical in
private lemma weightedSiftSum_eq_tsum (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    s.weightedSiftSum ord isUpper z y =
      ∑' k : {I : Ideal R // I ≠ ⊥},
        s.weights k *
          buchstabWeightSum ord.ord isUpper (s.primesFinset z) y []
            (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) := by
  have hs : ∀ d ∈ idealDivisors (s.prodPrimes z),
      Summable fun k : {I : Ideal R // I ≠ ⊥} ↦
        (rosserWeight ord.ord isUpper (s.primesFinset z) y d : ℝ) *
          (if d ∣ k.val then s.weights k else 0) := fun d _ ↦
    ((s.summable_weights_ite (d ∣ ·.val)).mul_left _).congr fun _ ↦ rfl
  rw [weightedSiftSum]
  simp_rw [multSum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun k ↦ ?_
  let fk : Ideal R → ℝ := fun d ↦ if d ∣ k.val then 1 else 0
  have hfk_top : fk ⊤ = 1 := by simp [fk]
  have hsum := sum_idealDivisors_rosserWeight_mul ord.ord isUpper (s.primesFinset z) y
    fk hfk_top (fun hIJ ↦ indicator_dvd_mul_of_isCoprime hIJ)
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [fk]
  split_ifs <;> ring

private lemma primesFinset_filter_lt_eq_primesBelow (ord : NormPrimeOrder R)
    {z : ℝ} {m : HeightOneSpectrum R} (hm : m ∈ s.primesFinset z) :
    (s.primesFinset z).filter (ord.ord.lt · m) = s.primesBelow ord m := by
  ext q
  simp only [Finset.mem_filter, s.mem_primesFinset, s.mem_primesBelow]
  refine ⟨fun ⟨⟨hq, _⟩, hlt⟩ ↦ ⟨hq, hlt⟩, fun ⟨hq, hlt⟩ ↦ ⟨⟨hq, ?_⟩, hlt⟩⟩
  have hqm : (Ideal.absNorm q.asIdeal : ℝ) ≤ Ideal.absNorm m.asIdeal := by
    exact_mod_cast ord.absNorm_le_of_lt hlt
  exact hqm.trans_lt (s.mem_primesFinset.mp hm).2

omit [Ring.HasFiniteQuotients R] in
private lemma prod_dvd_iff_forall_mem {T : Finset (HeightOneSpectrum R)} {k : Ideal R} :
    (∏ p ∈ T, p.asIdeal) ∣ k ↔ ∀ p ∈ T, p.asIdeal ∣ k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih =>
      rw [Finset.prod_insert hpt, Finset.forall_mem_insert]
      refine ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, ih.mp ((dvd_mul_left _ _).trans h)⟩,
        fun ⟨hp, ht⟩ ↦ ?_⟩
      exact (IsCoprime.prod_right fun q hqt ↦
        HeightOneSpectrum.isCoprime_of_ne p q (fun heq ↦ hpt (heq ▸ hqt))).mul_dvd
        hp (ih.mpr ht)

open Classical in
omit [IsDedekindDomain R] [Ring.HasFiniteQuotients R] in
private lemma abs_indicator_prod_mul_one_sub_le (k : Ideal R)
    (T₁ T₂ : Finset (HeightOneSpectrum R)) :
    |(∏ p ∈ T₁, (if p.asIdeal ∣ k then (1 : ℝ) else 0)) *
        ∏ q ∈ T₂, (1 - if q.asIdeal ∣ k then (1 : ℝ) else 0)| ≤ 1 := by
  have hnn : 0 ≤ (∏ p ∈ T₁, (if p.asIdeal ∣ k then (1 : ℝ) else 0)) *
      ∏ q ∈ T₂, (1 - if q.asIdeal ∣ k then (1 : ℝ) else 0) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  rw [abs_of_nonneg hnn]
  exact (mul_le_mul
    (Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
      (fun _ _ ↦ by split_ifs <;> norm_num))
    (Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
      (fun _ _ ↦ by split_ifs <;> norm_num))
    (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) zero_le_one).trans
    (by norm_num)

open Classical in
private lemma summable_weights_mul_buchstabBoundary (ord : NormPrimeOrder R)
    (isUpper : Bool) (n : ℕ) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    Summable fun k : {I : Ideal R // I ≠ ⊥} ↦
      s.weights k *
        buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
          (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) := by
  classical
  let := ord.ord
  rw [show (fun k : {I : Ideal R // I ≠ ⊥} ↦
      s.weights k *
        buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
          (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0)) =
    fun k ↦ s.weights k * ∑ T ∈ (s.primesFinset z).powerset,
      if hT : T.Nonempty then
        if T.card = n ∧ ValidBoundaryChain isUpper y [] (decList ord.ord T) then
          (∏ p ∈ T, if p.asIdeal ∣ k.val then (1 : ℝ) else 0) *
            ∏ q ∈ (s.primesFinset z).filter (ord.ord.lt · (T.min' hT)),
              (1 - if q.asIdeal ∣ k.val then (1 : ℝ) else 0)
        else 0
      else 0 from funext fun k ↦ by rw [buchstabBoundarySum]]
  refine s.summable_weights_mul_bdd (C := ((s.primesFinset z).powerset).card) fun k ↦ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun T _ ↦ ?_).trans (by simp)
  split_ifs
  · exact abs_indicator_prod_mul_one_sub_le k.val T _
  · norm_num
  · norm_num

open Classical in
/-- `(2.10)` ([Zaman2015], p. 9): `S_n(A, z)` as a sum of `S(A_{p₁⋯pₙ}, pₙ)` over valid
boundary chains of length `n`. -/
theorem siftSumTerm_eq_sum (ord : NormPrimeOrder R)
    (isUpper : Bool) (n : ℕ) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    s.siftSumTerm ord isUpper n z y =
      ∑ T ∈ (s.primesFinset z).powerset,
        if hT : T.Nonempty then
          if T.card = n ∧ ValidBoundaryChain isUpper y [] (decList ord.ord T) then
            (s.subsequence (∏ p ∈ T, p.asIdeal)).siftedSumBelow ord (letI := ord.ord; T.min' hT)
          else 0
        else 0 := by
  classical
  let := ord.ord
  have hs : ∀ T ∈ (s.primesFinset z).powerset,
      Summable fun k : {I : Ideal R // I ≠ ⊥} ↦ s.weights k *
        if hT : T.Nonempty then
          if T.card = n ∧ ValidBoundaryChain isUpper y [] (decList ord.ord T) then
            (∏ p ∈ T, (if p.asIdeal ∣ k.val then (1 : ℝ) else 0)) *
              ∏ q ∈ (s.primesFinset z).filter (ord.ord.lt · (T.min' hT)),
                (1 - if q.asIdeal ∣ k.val then (1 : ℝ) else 0)
          else 0
        else 0 := fun T _ ↦ s.summable_weights_mul_bdd (C := 1) fun k ↦ by
    split_ifs
    · exact abs_indicator_prod_mul_one_sub_le k.val T _
    · norm_num
    · norm_num
  rw [siftSumTerm]
  simp_rw [buchstabBoundarySum, Finset.mul_sum]
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  by_cases hTne : T.Nonempty
  · by_cases hc : T.card = n ∧ ValidBoundaryChain isUpper y [] (decList ord.ord T)
    · simp only [hTne, ↓reduceDIte, hc, and_self, ↓reduceIte]
      rw [siftedSumBelow, subsequence_prodPrimesBelow]
      dsimp only [subsequence]
      refine tsum_congr fun k ↦ ?_
      have hprod1 : (∏ p ∈ T, if p.asIdeal ∣ k.val then (1 : ℝ) else 0) =
          if (∏ p ∈ T, p.asIdeal) ∣ k.val then 1 else 0 := by
        by_cases hd : (∏ p ∈ T, p.asIdeal) ∣ k.val
        · rw [ite_eq_left hd, Finset.prod_eq_one]
          intro p hp
          simp [prod_dvd_iff_forall_mem.mp hd p hp]
        · rw [ite_eq_right hd]
          obtain ⟨p, hp⟩ := not_forall.mp (mt prod_dvd_iff_forall_mem.mpr hd)
          rw [not_imp] at hp
          exact Finset.prod_eq_zero hp.1 (by simp [hp.2])
      have hfilt_eq := s.primesFinset_filter_lt_eq_primesBelow ord
        (Finset.mem_powerset.mp hT (T.min'_mem hTne))
      have hprod2 : (∏ q ∈ s.primesBelow ord (T.min' hTne),
          (1 - if q.asIdeal ∣ k.val then (1 : ℝ) else 0)) =
          if IsCoprime k.val (s.prodPrimesBelow ord (T.min' hTne)) then 1 else 0 := by
        by_cases hcop : IsCoprime k.val (s.prodPrimesBelow ord (T.min' hTne))
        · rw [ite_eq_left hcop, Finset.prod_eq_one]
          intro q hq
          simp [(isCoprime_prod_prime_iff.mp hcop) q hq]
        · rw [ite_eq_right hcop]
          obtain ⟨q, hqB, hqd⟩ : ∃ q ∈ s.primesBelow ord (T.min' hTne), q.asIdeal ∣ k.val := by
            by_contra! hall
            exact hcop (isCoprime_prod_prime_iff.mpr hall)
          exact Finset.prod_eq_zero hqB (by simp [hqd])
      rw [hfilt_eq, hprod1, hprod2]
      split_ifs <;> ring
    · simp [hTne, hc]
  · simp [hTne]

open Classical in
/-- `(2.13)` ([Zaman2015], p. 9): `V_n(z)` as a sum of `g(p₁⋯pₙ) V(pₙ)` over valid boundary
chains of length `n`. -/
theorem siftFactorTerm_eq_sum (ord : NormPrimeOrder R)
    (isUpper : Bool) (n : ℕ) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    s.siftFactorTerm ord isUpper n z y =
      ∑ T ∈ (s.primesFinset z).powerset,
        if hT : T.Nonempty then
          if T.card = n ∧ ValidBoundaryChain isUpper y [] (decList ord.ord T) then
            s.density (∏ p ∈ T, p.asIdeal) * s.prodFactorBelow ord (letI := ord.ord; T.min' hT)
          else 0
        else 0 := by
  classical
  let := ord.ord
  rw [siftFactorTerm, buchstabBoundarySum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  by_cases hTne : T.Nonempty
  · by_cases hc : T.card = n ∧ ValidBoundaryChain isUpper y [] (decList ord.ord T)
    · have hdens : s.density (∏ p ∈ T, p.asIdeal) = ∏ p ∈ T, s.density p.asIdeal := by
        clear hT hTne hc
        induction T using Finset.induction_on with
        | empty => simpa using s.density_top
        | insert p t hpt ih =>
            rw [Finset.prod_insert hpt, Finset.prod_insert hpt, s.density_mul_of_isCoprime, ih]
            exact IsCoprime.prod_right fun q hqt ↦
              HeightOneSpectrum.isCoprime_of_ne p q (fun heq ↦ hpt (heq ▸ hqt))
      have hfilt_eq := s.primesFinset_filter_lt_eq_primesBelow ord
        (Finset.mem_powerset.mp hT (T.min'_mem hTne))
      simp only [hTne, ↓reduceDIte, hc, and_self, ↓reduceIte, hfilt_eq]
      rw [hdens]
      rfl
    · simp [hTne, hc]
  · simp [hTne]

theorem siftFactorTerm_nonneg (ord : NormPrimeOrder R) (isUpper : Bool) (n : ℕ) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    0 ≤ s.siftFactorTerm ord isUpper n z y := by
  refine buchstabBoundarySum_nonneg ord.ord isUpper n (s.primesFinset z) y [] ?_ ?_
  · intro p hp
    exact s.density_nonneg_prime p (s.mem_primesFinset.mp hp).1
  · intro p hp
    exact (s.density_lt_one_prime p (s.mem_primesFinset.mp hp).1).le

theorem siftSumTerm_nonneg (ord : NormPrimeOrder R) (isUpper : Bool) (n : ℕ) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    0 ≤ s.siftSumTerm ord isUpper n z y := by
  classical
  refine tsum_nonneg fun k ↦ mul_nonneg (s.weights_nonneg k) ?_
  refine buchstabBoundarySum_nonneg ord.ord isUpper n (s.primesFinset z) y [] ?_ ?_
  · intro _ _
    split_ifs <;> norm_num
  · intro _ _
    split_ifs <;> norm_num

private lemma siftedSum_eq_weightedSiftSum_general (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    s.siftedSum z =
      s.weightedSiftSum ord isUpper z y +
        (if isUpper then (-1 : ℝ) else 1) *
          ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter
              (· % 2 = if isUpper then 1 else 0),
            s.siftSumTerm ord isUpper n z y := by
  classical
  have h1 : s.siftedSum z =
      ∑' k : {I : Ideal R // I ≠ ⊥},
        s.weights k * ∏ p ∈ s.primesFinset z,
          (1 - if p.asIdeal ∣ k.val then (1 : ℝ) else 0) := by
    rw [siftedSum]
    refine tsum_congr fun k ↦ ?_
    by_cases hcop : IsCoprime k.val (s.prodPrimes z)
    · rw [ite_eq_left hcop, Finset.prod_eq_one]
      · exact (mul_one _).symm
      · intro p hp
        simp [(isCoprime_prod_prime_iff.mp hcop) p hp]
    · rw [ite_eq_right hcop]
      obtain ⟨p, hpS, hpd⟩ : ∃ p ∈ s.primesFinset z, p.asIdeal ∣ k.val := by
        by_contra! hall
        exact hcop (isCoprime_prod_prime_iff.mpr hall)
      exact (mul_eq_zero_of_right _ (Finset.prod_eq_zero hpS (by simp [hpd]))).symm
  have h2 : ∀ k : {I : Ideal R // I ≠ ⊥},
      s.weights k * ∏ p ∈ s.primesFinset z,
          (1 - if p.asIdeal ∣ k.val then (1 : ℝ) else 0) =
        s.weights k * buchstabWeightSum ord.ord isUpper (s.primesFinset z) y []
            (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) +
          (if isUpper then (-1 : ℝ) else 1) *
            ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter
                (· % 2 = if isUpper then 1 else 0),
              s.weights k *
                buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
                  (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) := by
    intro k
    have hid := prod_one_sub_eq_buchstabWeightSum ord.ord isUpper (s.primesFinset z) y []
      (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0)
    have hfilt : ∑ n ∈ Finset.Icc 1 (s.primesFinset z).card,
          buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
            (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) =
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter
            (· % 2 = if isUpper then 1 else 0),
          buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
            (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn' ↦ ?_
      exact buchstabBoundarySum_eq_zero_of_parity_ne ord.ord isUpper (s.primesFinset z) y [] _
        (fun hpar ↦ hn' (Finset.mem_filter.mpr ⟨hn, hpar⟩))
    rw [hid, hfilt, mul_add]
    congr 1
    rw [mul_left_comm, Finset.mul_sum]
  have hs1 : Summable fun k : {I : Ideal R // I ≠ ⊥} ↦
      s.weights k * buchstabWeightSum ord.ord isUpper (s.primesFinset z) y []
        (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) := by
    refine s.summable_weights_mul_bdd (C := ((s.primesFinset z).powerset).card) fun k ↦ ?_
    rw [buchstabWeightSum, ← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun T _ ↦ ?_).trans (by simp)
    split_ifs
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ by split_ifs <;> norm_num)
    · norm_num
  have hs2 : Summable fun k : {I : Ideal R // I ≠ ⊥} ↦
      (if isUpper then (-1 : ℝ) else 1) *
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter
            (· % 2 = if isUpper then 1 else 0),
          s.weights k *
            buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
              (fun p ↦ if p.asIdeal ∣ k.val then (1 : ℝ) else 0) :=
    (summable_sum fun n _ ↦
      s.summable_weights_mul_buchstabBoundary ord isUpper n z y).mul_left _
  rw [h1, tsum_congr h2, hs1.tsum_add hs2, weightedSiftSum_eq_tsum, tsum_mul_left]
  congr 2
  rw [Summable.tsum_finsetSum fun n _ ↦
    s.summable_weights_mul_buchstabBoundary ord isUpper n z y]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold siftSumTerm
  rfl

/-- `(2.8)` ([Zaman2015], p. 9): exact Buchstab identity for `S⁺(A, z)`. -/
theorem siftedSum_eq_weightedSiftSum_plus_sub (ord : NormPrimeOrder R) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    s.siftedSum z =
      s.weightedSiftSum ord true z y -
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter (· % 2 = 1),
          s.siftSumTerm ord true n z y := by
  simpa [sub_eq_add_neg] using s.siftedSum_eq_weightedSiftSum_general ord true z y

/-- `(2.9)` ([Zaman2015], p. 9): exact Buchstab identity for `S⁻(A, z)`. -/
theorem siftedSum_eq_weightedSiftSum_minus_add (ord : NormPrimeOrder R) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    s.siftedSum z =
      s.weightedSiftSum ord false z y +
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter (· % 2 = 0),
          s.siftSumTerm ord false n z y := by
  simpa using s.siftedSum_eq_weightedSiftSum_general ord false z y

/-- `(2.4)` lower bound ([Zaman2015], p. 8): `S⁻(A, z) ≤ S(A, z)`. -/
theorem weightedSiftSum_minus_le_siftedSum (ord : NormPrimeOrder R) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    s.weightedSiftSum ord false z y ≤ s.siftedSum z := by
  rw [s.siftedSum_eq_weightedSiftSum_minus_add ord z y, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun n _ ↦ s.siftSumTerm_nonneg ord false n z y

/-- `(2.4)` upper bound ([Zaman2015], p. 8): `S(A, z) ≤ S⁺(A, z)`. -/
theorem siftedSum_le_weightedSiftSum_plus (ord : NormPrimeOrder R) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    s.siftedSum z ≤ s.weightedSiftSum ord true z y := by
  rw [s.siftedSum_eq_weightedSiftSum_plus_sub ord z y]
  exact sub_le_self _ (Finset.sum_nonneg fun n _ ↦ s.siftSumTerm_nonneg ord true n z y)

private lemma prodFactor_eq_mainWeightSum_general (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    s.prodFactor z =
      s.mainWeightSum ord isUpper z y +
        (if isUpper then (-1 : ℝ) else 1) *
          ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter
              (· % 2 = if isUpper then 1 else 0),
            s.siftFactorTerm ord isUpper n z y := by
  rw [prodFactor, prod_one_sub_eq_buchstabWeightSum ord.ord isUpper (s.primesFinset z) y []
    (fun p ↦ s.density p.asIdeal)]
  have hmain : buchstabWeightSum ord.ord isUpper (s.primesFinset z) y []
      (fun p ↦ s.density p.asIdeal) = s.mainWeightSum ord isUpper z y :=
    (sum_idealDivisors_rosserWeight_mul ord.ord isUpper (s.primesFinset z) y s.density
      s.density_top s.density_mul_of_isCoprime).symm
  have hfilt : ∑ n ∈ Finset.Icc 1 (s.primesFinset z).card,
        buchstabBoundarySum ord.ord isUpper n (s.primesFinset z) y []
          (fun p ↦ s.density p.asIdeal) =
      ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter
          (· % 2 = if isUpper then 1 else 0),
        s.siftFactorTerm ord isUpper n z y := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hn' ↦ ?_
    exact buchstabBoundarySum_eq_zero_of_parity_ne ord.ord isUpper (s.primesFinset z) y [] _
      (fun hpar ↦ hn' (Finset.mem_filter.mpr ⟨hn, hpar⟩))
  rw [hmain, hfilt]

/-- `(2.11)` ([Zaman2015], p. 9): exact Buchstab identity for `V⁺(D, z)`. -/
theorem prodFactor_eq_mainWeightSum_plus_sub (ord : NormPrimeOrder R) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    s.prodFactor z =
      s.mainWeightSum ord true z y -
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter (· % 2 = 1),
          s.siftFactorTerm ord true n z y := by
  simpa [sub_eq_add_neg] using s.prodFactor_eq_mainWeightSum_general ord true z y

/-- `(2.12)` ([Zaman2015], p. 9): exact Buchstab identity for `V⁻(D, z)`. -/
theorem prodFactor_eq_mainWeightSum_minus_add (ord : NormPrimeOrder R) (z : ℝ)
    (y : List (HeightOneSpectrum R) → ℝ) :
    s.prodFactor z =
      s.mainWeightSum ord false z y +
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter (· % 2 = 0),
          s.siftFactorTerm ord false n z y := by
  simpa using s.prodFactor_eq_mainWeightSum_general ord false z y

end IdealSieve

private example :
    let p2 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two))
    let s : IdealSieve ℤ :=
      { weights := fun n ↦ by classical exact if n.val = ⊤ then 1 else 0
        weights_nonneg := fun n ↦ by classical split_ifs <;> norm_num
        weights_summable := by
          classical
          refine summable_of_ne_finset_zero (s := {⟨⊤, top_ne_bot⟩}) fun n hn ↦ ?_
          have hne : n.val ≠ ⊤ := fun h ↦ hn (Finset.mem_singleton.mpr (Subtype.ext h))
          simp [hne]
        primes := {p2}
        totalMass := 1
        density := fun d ↦ (Ideal.absNorm d : ℝ)⁻¹
        density_top := by simp
        density_mul_of_isCoprime := fun {I J} _ ↦ by
          simp [mul_comm]
        density_nonneg_prime := fun _ _ ↦ by positivity
        density_lt_one_prime := fun p hp ↦ by
          have hp2 : p = p2 := Set.mem_singleton_iff.mp hp
          rw [hp2]
          have hnorm : Ideal.absNorm p2.asIdeal = 2 := by
            simp [p2, Ideal.absNorm_span_singleton]
          rw [hnorm]
          norm_num }
    let ord := canonicalNormPrimeOrder ℤ
    let y : List (HeightOneSpectrum ℤ) → ℝ := fun _ ↦ 3
    s.weightedSiftSum ord false 3 y ≤ s.siftedSum 3 ∧
      s.siftedSum 3 ≤ s.weightedSiftSum ord true 3 y ∧
      s.siftedSum 3 = s.weightedSiftSum ord true 3 y -
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset 3).card).filter (· % 2 = 1),
          s.siftSumTerm ord true n 3 y ∧
      s.prodFactor 3 = s.mainWeightSum ord false 3 y +
        ∑ n ∈ (Finset.Icc 1 (s.primesFinset 3).card).filter (· % 2 = 0),
          s.siftFactorTerm ord false n 3 y := by
  intro p2 s ord y
  exact ⟨s.weightedSiftSum_minus_le_siftedSum ord 3 y,
    s.siftedSum_le_weightedSiftSum_plus ord 3 y,
    s.siftedSum_eq_weightedSiftSum_plus_sub ord 3 y,
    s.prodFactor_eq_mainWeightSum_minus_add ord 3 y⟩

end IdealSieve

end Cslib.NumberTheory.ZeroDimensionalSieve
