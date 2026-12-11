/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Low-Density Conflict Coloring and Non-Disjointness Counterexamples

Conflict-graph coloring and non-disjointness lower bounds from Singh, Jia, and Kate (*Fuzzy
Private Set Intersection for Real-World Datasets*, IACR ePrint 2026/441):

1. **Conflict graph and `ρ`-low density**: `conflictGraph d δ X` links distinct sender centers
   within distance `2 * δ`; `IsLowDensity d δ ρ X` bounds its maximum degree by `ρ`.
2. **Computable greedy `(ρ + 1)`-coloring and optimality**: `lowDensityColoring d δ ρ X`
   partitions any `ρ`-low-density input into `ρ + 1` `2δ`-separated classes
   (`exists_separated_coloring_of_lowDensity`), and `chromatic_lower_bound_clique` rules out any
   `ρ`-coloring in the presence of a `(ρ + 1)`-clique.
3. **Non-disjointness failure modes**: when sender `δ`-balls may overlap, one-per-cell spatial
   hashing suffers false negatives (`nonDisjoint_cellCollision_falseNegative`) and any
   multiplicity-revealing view allows distinguishing advantage `1` between sets with identical
   ideal fuzzy intersection (`nonDisjoint_multiplicity_leakage_eq_one`).

## Main definitions

* `Cslib.Crypto.Protocols.LowDensityFPSI.SymmDist`: symmetric `ℕ`-valued distance, with `intAbs`
  on `ℤ`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.conflictGraph`: the `2δ`-conflict `SimpleGraph`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.IsLowDensity`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.IsSeparated`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.IsSeparatedColoring`: low-density and `2δ`-separation
  predicates.
* `Cslib.Crypto.Protocols.LowDensityFPSI.lowDensityColoring`: computable greedy `(ρ + 1)`-coloring.
* `Cslib.Crypto.Protocols.LowDensityFPSI.fuzzyBit`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.fuzzyInter`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.matchCount`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.gridCell`: fuzzy matching and 1D width-`(2 * δ + 1)`
  spatial cells.

## Main results

* `Cslib.Crypto.Protocols.LowDensityFPSI.isLowDensity_iff`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.isSeparatedColoring_iff`: combinatorial characterizations.
* `Cslib.Crypto.Protocols.LowDensityFPSI.greedyColorNat_ne_of_adj`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.greedyColorNat_le_degree`: properness and degree bound.
* `Cslib.Crypto.Protocols.LowDensityFPSI.lowDensityColoring_separated`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.exists_separated_coloring_of_lowDensity`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.colorable_of_lowDensity`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.chromatic_lower_bound_clique`: `(ρ + 1)` separated
  classes suffice under `ρ`-low density and are tight against `(ρ + 1)`-cliques.
* `Cslib.Crypto.Protocols.LowDensityFPSI.nonDisjoint_cellCollision_falseNegative`,
  `Cslib.Crypto.Protocols.LowDensityFPSI.nonDisjoint_multiplicity_leakage_eq_one`: correctness
  and privacy failure modes without `2δ`-separation.

## References

* S. Singh, Y. Jia, and A. Kate, *Fuzzy Private Set Intersection for Real-World Datasets*,
  Cryptology ePrint Archive, Paper 2026/441, 2026 [SinghJiaKate2026].
-/

public section

open scoped Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.LowDensityFPSI

/-! ### 1. Symmetric distances, conflict graphs, and `ρ`-low density -/

/-- A symmetric `ℕ`-valued distance function on `α` (no triangle inequality is required). -/
structure SymmDist (α : Type*) where
  /-- The underlying distance function. -/
  toFun : α → α → ℕ
  /-- Symmetry of the distance. -/
  symm' : ∀ a b, toFun a b = toFun b a

namespace SymmDist

variable {α : Type*}

instance : CoeFun (SymmDist α) (fun _ ↦ α → α → ℕ) := ⟨SymmDist.toFun⟩

/-- Symmetry of a `SymmDist`. -/
theorem symm (d : SymmDist α) (a b : α) : d a b = d b a := d.symm' a b

/-- The absolute-difference distance `|a - b|` on `ℤ`. -/
@[expose] def intAbs : SymmDist ℤ :=
  ⟨fun a b ↦ (a - b).natAbs, fun a b ↦ by rw [← Int.natAbs_neg, neg_sub]⟩

/-- Evaluation of `SymmDist.intAbs`. -/
@[simp] theorem intAbs_apply (a b : ℤ) : intAbs a b = (a - b).natAbs := rfl

end SymmDist

section ConflictGraph

variable {α : Type*} {n : ℕ}

/-- The `2δ`-conflict graph of centers `X`: distinct indices are adjacent iff their centers lie
within distance `2 * δ` (so their closed `δ`-balls may intersect). -/
@[expose] def conflictGraph (d : SymmDist α) (δ : ℕ) (X : Fin n → α) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ d (X i) (X j) ≤ 2 * δ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, d.symm (X _) (X _) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (d : SymmDist α) (δ : ℕ) (X : Fin n → α) : DecidableRel (conflictGraph d δ X).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ d (X i) (X j) ≤ 2 * δ))

/-- `X` is `ρ`-low-density at radius `δ`: every center conflicts with at most `ρ` others. -/
def IsLowDensity (d : SymmDist α) (δ ρ : ℕ) (X : Fin n → α) : Prop :=
  ∀ i, (conflictGraph d δ X).degree i ≤ ρ

/-- Characterization of `ρ`-low density by filtered conflict counts. -/
theorem isLowDensity_iff {d : SymmDist α} {δ ρ : ℕ} {X : Fin n → α} :
    IsLowDensity d δ ρ X ↔
      ∀ i, (Finset.univ.filter fun j ↦ (conflictGraph d δ X).Adj i j).card ≤ ρ := by
  simp only [IsLowDensity, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

/-- A family `S` of centers is `2δ`-separated: distinct centers have distance strictly exceeding
`2 * δ`. -/
@[expose] def IsSeparated (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) : Prop :=
  ∀ i j, i ≠ j → 2 * δ < d (S i) (S j)

/-- A coloring `c` of `X` is `2δ`-separated: every color class is `2δ`-separated. -/
@[expose] def IsSeparatedColoring (d : SymmDist α) (δ : ℕ) (X : Fin n → α) {k : ℕ}
    (c : Fin n → Fin k) : Prop :=
  ∀ i j, i ≠ j → c i = c j → 2 * δ < d (X i) (X j)

/-- Separated colorings are exactly proper colorings of the `2δ`-conflict graph. -/
theorem isSeparatedColoring_iff {d : SymmDist α} {δ : ℕ} {X : Fin n → α} {k : ℕ}
    {c : Fin n → Fin k} :
    IsSeparatedColoring d δ X c ↔ ∀ i j, (conflictGraph d δ X).Adj i j → c i ≠ c j := by
  refine ⟨fun h i j hij hc ↦ absurd (h i j hij.1 hc) (not_lt.2 hij.2), fun h i j hij hc ↦ ?_⟩
  by_contra hle
  exact h i j ⟨hij, not_lt.1 hle⟩ hc

end ConflictGraph

/-! ### 2. Computable greedy coloring -/

section Greedy

/-- The least natural number in `0, …, S.card` absent from `S`. -/
@[expose] def mex (S : Finset ℕ) : ℕ :=
  ((List.range (S.card + 1)).find? fun m ↦ decide (m ∉ S)).getD 0

private theorem mex_spec (S : Finset ℕ) : mex S ∉ S ∧ mex S ≤ S.card := by
  have hex : ∃ m, m ∈ List.range (S.card + 1) ∧ decide (m ∉ S) = true := by
    by_contra h
    push Not at h
    have hsub : Finset.range (S.card + 1) ⊆ S := fun m hm ↦ by
      simpa using h m (List.mem_range.2 (Finset.mem_range.1 hm))
    simpa using Finset.card_le_card hsub
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  have hmS : decide (m ∉ S) = true := List.find?_some (p := fun x ↦ decide (x ∉ S)) hm
  have hmr := List.mem_range.1 (List.mem_of_find?_eq_some hm)
  simp only [mex, hm, Option.getD_some]
  exact ⟨of_decide_eq_true hmS, Nat.lt_succ_iff.1 hmr⟩

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Colors `g j` assigned to earlier neighbors `j < i` of `i`. -/
@[expose] def usedColors (g : Fin n → ℕ) (i : Fin n) : Finset ℕ :=
  (Finset.univ.filter fun j ↦ j < i ∧ G.Adj j i).image g

/-- Stage `k` of greedy coloring: vertices `< k` are colored in order with the least color unused
by earlier neighbors. -/
@[expose] def greedyStage : ℕ → Fin n → ℕ
  | 0 => fun _ ↦ 0
  | k + 1 => fun j ↦ if j.val = k then mex (usedColors G (greedyStage k) j) else greedyStage k j

/-- The greedy color assigned to vertex `i` in `ℕ`. -/
@[expose] def greedyColorNat (i : Fin n) : ℕ :=
  greedyStage G (i.val + 1) i

private theorem greedyStage_stable {k : ℕ} {j : Fin n} (h : j.val < k) :
    greedyStage G k j = greedyColorNat G j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · simp [greedyStage, Nat.ne_of_lt h, ih h]
    · subst h
      rfl

private theorem greedyColorNat_eq (i : Fin n) :
    greedyColorNat G i = mex (usedColors G (greedyColorNat G) i) := by
  have hcongr : usedColors G (greedyStage G i.val) i = usedColors G (greedyColorNat G) i :=
    Finset.image_congr fun j hj ↦
      greedyStage_stable G (Fin.lt_def.1 (Finset.mem_filter.1 hj).2.1)
  rw [← hcongr]
  exact ite_eq_left rfl

private theorem card_usedColors_le (g : Fin n → ℕ) (i : Fin n) :
    (usedColors G g i).card ≤ G.degree i := by
  refine Finset.card_image_le.trans ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact G.adj_symm hj.2

/-- Every vertex's greedy color is at most its graph degree. -/
theorem greedyColorNat_le_degree (i : Fin n) : greedyColorNat G i ≤ G.degree i := by
  rw [greedyColorNat_eq]
  exact (mex_spec _).2.trans (card_usedColors_le G _ i)

private theorem greedyColorNat_ne_of_lt {i j : Fin n} (hij : i < j) (h : G.Adj i j) :
    greedyColorNat G i ≠ greedyColorNat G j := by
  intro heq
  have hmem : greedyColorNat G i ∈ usedColors G (greedyColorNat G) j :=
    Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, h⟩, rfl⟩
  have hnot := (mex_spec (usedColors G (greedyColorNat G) j)).1
  rw [← greedyColorNat_eq, ← heq] at hnot
  exact hnot hmem

/-- `greedyColorNat` is a proper coloring of `G`. -/
theorem greedyColorNat_ne_of_adj {i j : Fin n} (h : G.Adj i j) :
    greedyColorNat G i ≠ greedyColorNat G j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact greedyColorNat_ne_of_lt G hij h
  · exact absurd h G.irrefl
  · exact (greedyColorNat_ne_of_lt G hij (G.adj_symm h)).symm

/-- Total greedy coloring truncated to `Fin (ρ + 1)` (untruncated whenever every degree `≤ ρ`).
-/
@[expose] def greedyColoring (ρ : ℕ) (i : Fin n) : Fin (ρ + 1) :=
  ⟨min (greedyColorNat G i) ρ, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem greedyColoring_val {ρ : ℕ} (hdeg : ∀ i, G.degree i ≤ ρ) (i : Fin n) :
    (greedyColoring G ρ i).val = greedyColorNat G i :=
  min_eq_left ((greedyColorNat_le_degree G i).trans (hdeg i))

private theorem greedyColoring_ne_of_adj {ρ : ℕ} (hdeg : ∀ i, G.degree i ≤ ρ) {i j : Fin n}
    (h : G.Adj i j) : greedyColoring G ρ i ≠ greedyColoring G ρ j := fun heq ↦
  greedyColorNat_ne_of_adj G h (by
    rw [← greedyColoring_val G hdeg, ← greedyColoring_val G hdeg, heq])

end Greedy

/-! ### 3. Separated colorings under `ρ`-low density and clique tightness -/

section LowDensity

variable {α : Type*} {n : ℕ} {d : SymmDist α} {δ ρ : ℕ} {X : Fin n → α}

/-- Computable greedy `(ρ + 1)`-coloring of the `2δ`-conflict graph of `X`. -/
@[expose] def lowDensityColoring (d : SymmDist α) (δ ρ : ℕ) (X : Fin n → α) :
    Fin n → Fin (ρ + 1) :=
  greedyColoring (conflictGraph d δ X) ρ

/-- On a `ρ`-low-density input, `lowDensityColoring` produces `2δ`-separated classes. -/
theorem lowDensityColoring_separated (h : IsLowDensity d δ ρ X) :
    IsSeparatedColoring d δ X (lowDensityColoring d δ ρ X) :=
  isSeparatedColoring_iff.2 fun _ _ hadj ↦ greedyColoring_ne_of_adj _ h hadj

/-- Every `ρ`-low-density input splits into `ρ + 1` `2δ`-separated color classes. -/
theorem exists_separated_coloring_of_lowDensity (h : IsLowDensity d δ ρ X) :
    ∃ c : Fin n → Fin (ρ + 1), IsSeparatedColoring d δ X c :=
  ⟨_, lowDensityColoring_separated h⟩

/-- The `2δ`-conflict graph of a `ρ`-low-density input is `(ρ + 1)`-colorable. -/
theorem colorable_of_lowDensity (h : IsLowDensity d δ ρ X) :
    (conflictGraph d δ X).Colorable (ρ + 1) :=
  ⟨SimpleGraph.Coloring.mk (lowDensityColoring d δ ρ X) fun hadj ↦
    greedyColoring_ne_of_adj _ h hadj⟩

/-- A `(ρ + 1)`-clique of pairwise `≤ 2δ`-close centers forbids any `2δ`-separated `ρ`-coloring.
-/
theorem chromatic_lower_bound_clique {s : Finset (Fin n)}
    (hs : (conflictGraph d δ X).IsNClique (ρ + 1) s) :
    ¬ ∃ c : Fin n → Fin ρ, IsSeparatedColoring d δ X c := by
  rintro ⟨c, hc⟩
  obtain ⟨i, hi, j, hj, hij, hcij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := Finset.univ) (by simp [hs.card_eq]) (f := c)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))
  exact absurd (hs.isClique (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij).2
    (not_le.2 (hc i j hij hcij))

end LowDensity

/-! ### 4. Fuzzy matching and non-disjointness failure modes -/

section FuzzyMatching

variable {α : Type*}

/-- Boolean fuzzy membership indicator `[∃ k, d y (S k) ≤ δ]`. -/
@[expose] def fuzzyBit (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (y : α) : Bool :=
  decide (∃ k, d y (S k) ≤ δ)

/-- Characterization of `fuzzyBit d δ S y = true`. -/
@[simp] theorem fuzzyBit_eq_true {d : SymmDist α} {δ m : ℕ} {S : Fin m → α} {y : α} :
    fuzzyBit d δ S y = true ↔ ∃ k, d y (S k) ≤ δ := decide_eq_true_iff

/-- The ideal fuzzy intersection `{y ∈ Y | ∃ k, d y (S k) ≤ δ}`. -/
@[expose] def fuzzyInter (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (Y : Finset α) :
    Finset α :=
  Y.filter fun y ↦ ∃ k, d y (S k) ≤ δ

/-- Number of sender centers within distance `δ` of `y`. -/
@[expose] def matchCount (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (y : α) : ℕ :=
  (Finset.univ.filter fun k ↦ d y (S k) ≤ δ).card

end FuzzyMatching

section FailureModes

/-- One-dimensional spatial-hashing grid cell `x / (2 * δ + 1)` (`Int.ediv`). -/
@[expose] def gridCell (δ : ℕ) (x : ℤ) : ℤ :=
  x / ((2 * δ + 1 : ℕ) : ℤ)

/-- Sound one-per-cell encoder of width `2 * δ + 1`: each cell holds at most one center from `X`
belonging to that cell. -/
@[expose] def IsSoundCellEncoder (δ : ℕ) (enc : Finset ℤ → ℤ → Option ℤ) : Prop :=
  ∀ X cell c, enc X cell = some c → c ∈ X ∧ gridCell δ c = cell

/-- Exact fuzzy membership decoding at radius `δ` on `ℤ`. -/
@[expose] def IsCorrectOn (enc : Finset ℤ → ℤ → Option ℤ) (dec : (ℤ → Option ℤ) → ℤ → Bool)
    (δ : ℕ) (X : Finset ℤ) : Prop :=
  ∀ y, dec (enc X) y = true ↔ ∃ x ∈ X, (y - x).natAbs ≤ δ

/-- A finite set of integers is `2δ`-separated. -/
@[expose] def IsSeparatedFinset (δ : ℕ) (X : Finset ℤ) : Prop :=
  ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 2 * δ < (x - x').natAbs

private theorem cellEnc_eq_none {enc : Finset ℤ → ℤ → Option ℤ}
    (hsound : IsSoundCellEncoder 1 enc) {X : Finset ℤ} (hX : X ⊆ {0, 1}) {c : ℤ} (hc : c ≠ 0) :
    enc X c = none := by
  cases h : enc X c with
  | none => rfl
  | some x =>
    obtain ⟨hx, hcell⟩ := hsound X c x h
    have hx01 : x = 0 ∨ x = 1 := by simpa using hX hx
    rcases hx01 with rfl | rfl
    · simp only [gridCell] at hcell
      exact absurd hcell.symm hc
    · simp only [gridCell] at hcell
      exact absurd hcell.symm hc

private theorem cellEnc_ext {enc : Finset ℤ → ℤ → Option ℤ} (hsound : IsSoundCellEncoder 1 enc)
    {X X' : Finset ℤ} (hX : X ⊆ {0, 1}) (hX' : X' ⊆ {0, 1}) (h0 : enc X 0 = enc X' 0) :
    enc X = enc X' := by
  funext c
  by_cases hc : c = 0
  · subst hc
    exact h0
  · rw [cellEnc_eq_none hsound hX hc, cellEnc_eq_none hsound hX' hc]

private theorem close_iff_of_enc_eq {enc : Finset ℤ → ℤ → Option ℤ}
    {dec : (ℤ → Option ℤ) → ℤ → Bool} {δ : ℕ} {X X' : Finset ℤ} (h : enc X = enc X')
    (hX : IsCorrectOn enc dec δ X) (hX' : IsCorrectOn enc dec δ X') (y : ℤ) :
    (∃ x ∈ X, (y - x).natAbs ≤ δ) ↔ ∃ x ∈ X', (y - x).natAbs ≤ δ := by
  rw [← hX y, ← hX' y, h]

private theorem cellEnc_zero_cases {enc : Finset ℤ → ℤ → Option ℤ}
    (hsound : IsSoundCellEncoder 1 enc) (X : Finset ℤ) :
    enc X 0 = none ∨ ∃ x ∈ X, enc X 0 = some x := by
  cases h : enc X 0 with
  | none => exact Or.inl rfl
  | some x => exact Or.inr ⟨x, (hsound X 0 x h).1, rfl⟩

/-- **Failure Mode A (correctness break)**: at `δ = 1` (width `3`), `0` and `1` collide in cell
`0`, so no one-per-cell protocol correct on all `2`-separated sets can be correct on `{0, 1}`. -/
theorem nonDisjoint_cellCollision_falseNegative (enc : Finset ℤ → ℤ → Option ℤ)
    (dec : (ℤ → Option ℤ) → ℤ → Bool) (hsound : IsSoundCellEncoder 1 enc)
    (hsep : ∀ X, IsSeparatedFinset 1 X → IsCorrectOn enc dec 1 X) :
    gridCell 1 0 = 0 ∧ gridCell 1 1 = 0 ∧ ¬ IsSeparatedFinset 1 {0, 1} ∧
      ¬ IsCorrectOn enc dec 1 {0, 1} := by
  refine ⟨by decide, by decide, fun h ↦ absurd (h 0 (by simp) 1 (by simp) (by decide))
    (by decide), fun hc ↦ ?_⟩
  have h0 := hsep {0} (by simp [IsSeparatedFinset])
  have h1 := hsep {1} (by simp [IsSeparatedFinset])
  have he := hsep ∅ (by simp [IsSeparatedFinset])
  have hE : enc ∅ 0 = none := by
    rcases cellEnc_zero_cases hsound ∅ with h | ⟨x, hx, _⟩
    · exact h
    · exact absurd hx (Finset.notMem_empty x)
  have key := fun (X' : Finset ℤ) (hX' : X' ⊆ {0, 1}) (hc' : IsCorrectOn enc dec 1 X')
      (h0' : enc {0, 1} 0 = enc X' 0) ↦
    close_iff_of_enc_eq (cellEnc_ext hsound subset_rfl hX' h0') hc hc'
  have hS0 : ({0} : Finset ℤ) ⊆ {0, 1} := by simp
  have hS1 : ({1} : Finset ℤ) ⊆ {0, 1} := by simp
  have hSe : (∅ : Finset ℤ) ⊆ {0, 1} := Finset.empty_subset _
  rcases cellEnc_zero_cases hsound {0, 1} with h | ⟨x, hx, hx0⟩
  · exact absurd (key ∅ hSe he (h.trans hE.symm) 0) (by decide)
  have hx01 : x = 0 ∨ x = 1 := by simpa using hx
  rcases hx01 with rfl | rfl
  · rcases cellEnc_zero_cases hsound {0} with h' | ⟨x', hx', h'⟩
    · exact absurd (close_iff_of_enc_eq (cellEnc_ext hsound hS0 hSe (h'.trans hE.symm)) h0 he 0)
        (by decide)
    · rw [Finset.mem_singleton.1 hx'] at h'
      exact absurd (key {0} hS0 h0 (hx0.trans h'.symm) 2) (by decide)
  · rcases cellEnc_zero_cases hsound {1} with h' | ⟨x', hx', h'⟩
    · exact absurd (close_iff_of_enc_eq (cellEnc_ext hsound hS1 hSe (h'.trans hE.symm)) h1 he 1)
        (by decide)
    · rw [Finset.mem_singleton.1 hx'] at h'
      exact absurd (key {1} hS1 h1 (hx0.trans h'.symm) (-1)) (by decide)

private theorem dist_eq_one_of_reveals {V β : Type*} [Fintype V] {p q : PMF V} (f : V → β)
    {a b : β} (hab : a ≠ b) (hp : ∀ v ∈ p.support, f v = a) (hq : ∀ v ∈ q.support, f v = b) :
    dist p q = 1 :=
  Cslib.Probability.PMF.dist_eq_one_of_disjoint_support
    (Set.disjoint_left.2 fun v hvp hvq ↦ hab ((hp v hvp).symm.trans (hq v hvq)))

/-- **Failure Mode B (privacy break — multiplicity leakage)**: `[0, 1]` and `[0, 10]` share
ideal intersection `{0}` with `Y = {0}` at `δ = 1`, yet any view revealing `matchCount`
distinguishes them with advantage and statistical distance `1` (no simulator beats error `1 / 2`).
-/
theorem nonDisjoint_multiplicity_leakage_eq_one {V : Type*} [Fintype V]
    (view : (Fin 2 → ℤ) → PMF V) (reveal : V → ℕ)
    (hview : ∀ X, ∀ v ∈ (view X).support, reveal v = matchCount SymmDist.intAbs 1 X 0) :
    fuzzyInter SymmDist.intAbs 1 ![0, 1] {0} = {0} ∧
      fuzzyInter SymmDist.intAbs 1 ![0, 10] {0} = {0} ∧
      matchCount SymmDist.intAbs 1 ![0, 1] 0 = 2 ∧ matchCount SymmDist.intAbs 1 ![0, 10] 0 = 1 ∧
      (view ![0, 1]).toOuterMeasure {v | reveal v = 2} -
        (view ![0, 10]).toOuterMeasure {v | reveal v = 2} = 1 ∧
      dist (view ![0, 1]) (view ![0, 10]) = 1 ∧
      ∀ (sim : PMF V) (ε : ℝ), dist (view ![0, 1]) sim ≤ ε → dist (view ![0, 10]) sim ≤ ε →
        1 / 2 ≤ ε := by
  have h1 : matchCount SymmDist.intAbs 1 ![(0 : ℤ), 1] 0 = 2 := by decide
  have h2 : matchCount SymmDist.intAbs 1 ![(0 : ℤ), 10] 0 = 1 := by decide
  have hp : ∀ v ∈ (view ![0, 1]).support, reveal v = 2 := fun v hv ↦ (hview _ v hv).trans h1
  have hq : ∀ v ∈ (view ![0, 10]).support, reveal v = 1 := fun v hv ↦ (hview _ v hv).trans h2
  have hdist := dist_eq_one_of_reveals reveal (by decide : (2 : ℕ) ≠ 1) hp hq
  refine ⟨by decide, by decide, h1, h2, ?_, hdist, fun sim ε hs1 hs2 ↦ ?_⟩
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun v hv ↦ (hp v hv :),
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
        (Set.disjoint_left.2 fun v hv (hv' : reveal v = 2) ↦
          absurd ((hq v hv).symm.trans hv') (by decide)),
      tsub_zero]
  · have htri : (1 : ℝ) ≤ ε + ε :=
      hdist ▸ (dist_triangle_right (view ![0, 1]) (view ![0, 10]) sim).trans (add_le_add hs1 hs2)
    have hdiv : (1 : ℝ) / 2 ≤ (ε + ε) / 2 := div_le_div_of_nonneg_right htri (by norm_num)
    rw [add_div, add_halves] at hdiv
    exact hdiv

end FailureModes

/-- Concrete boundary witness: greedy `3`-coloring on `[0, 1, 2, 10]`, `3`-clique infeasibility
with `2` colors, and negative Euclidean `Int.ediv` boundary `gridCell 1 (-1) = -1`. -/
private example :
    let X : Fin 4 → ℤ := ![0, 1, 2, 10]
    IsLowDensity SymmDist.intAbs 1 2 X ∧
    (conflictGraph SymmDist.intAbs 1 X).IsNClique 3 {0, 1, 2} ∧
    lowDensityColoring SymmDist.intAbs 1 2 X = ![0, 1, 2, 0] ∧
    (conflictGraph SymmDist.intAbs 1 X).Colorable 3 ∧
    (¬ ∃ c : Fin 4 → Fin 2, IsSeparatedColoring SymmDist.intAbs 1 X c) ∧
    gridCell 1 (-1) = -1 := by
  intro X
  have hlow : IsLowDensity SymmDist.intAbs 1 2 X := isLowDensity_iff.2 (by decide)
  have hclq : (conflictGraph SymmDist.intAbs 1 X).IsNClique 3 {0, 1, 2} := by decide
  exact ⟨hlow, hclq, by decide, colorable_of_lowDensity hlow,
    chromatic_lower_bound_clique hclq, by decide⟩

end Cslib.Crypto.Protocols.LowDensityFPSI
