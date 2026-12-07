/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# Cuckoo Pseudoforest Characterizations, Simple Tabulation Dichotomy, and `3`-Wise Linear Probing

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` characterizations in dictionary hashing,
complementing `CuckooHashing` ([PaghRodler2004]), `DoubleTabulation` ([Thorup2013]), and
`LinearProbing.FiveWise` ([PaghPaghRuzic2009]):

1. **Exact `(d, b)`-Cuckoo Hypergraph and `(2, 1)`-Cuckoo Pseudoforest Equivalences** (Hakimi,
   1965; Fotakis, Pagh, Sanders, and Spirakis, 2005; Dietzfelbinger and Weidling, 2007): 3-way
   Hall–Hakimi characterization, computable `cuckooComponent` pseudoforest `iff` (self-loops and
   parallel edges included), dynamic single-key insertion dichotomy, and two-table specialization.
2. **Simple Tabulation Exact `3`-Wise Independence and `4`-Tuple Dichotomy** (Pătraşcu and Thorup,
   2012): exact `k`-wise independence for `k ≤ 3` and `1 ≤ c` over every finite `AddCommGroup`,
   exact `IsEvenQuad` 4-tuple dichotomy over elementary abelian `2`-groups, and `4`-wise
   classification `c ≤ 1 ∨ Fintype.card α ≤ 1`.
3. **Linear Probing Failure under Exact `3`-Wise Independence** (cf. Pătraşcu and Thorup, 2010):
   insertion-order invariance, cyclic overflow pigeonhole, and exact `1 + (b - 3) / 256` average
   probe lower bound (`Ω(log₂ m)`) for Boolean affine hashing at constant load `3 / 4`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCapacitatedPlaceable`,
  `SatisfiesKeyHall`, `SatisfiesBucketDensity`: `(d, b)`-cuckoo placement, key-side Hall expansion,
  and bucket-side Hakimi density predicates.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCuckooPlaceable`,
  `cuckooSimpleGraph`, `cuckooStep`, `cuckooComponent`, `inducedEdgeCount`,
  `IsCuckooPseudoforest`: `(2, 1)`-cuckoo multigraph placement and computable connected-component
  pseudoforest predicate.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTabEvalGroup`,
  `IsExactKWiseSimpleTab`, `IsEvenQuad`: additive-group simple tabulation, zero-`Real` exact
  `k`-wise uniformity, and `4`-tuple XOR-rectangle predicate.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.cyclicSlot`, `skipOccupiedAux`,
  `linearProbeInsertSlot`, `linearProbeOccupiedList`, `linearProbingProbes`: open-addressed linear
  probing occupancy and unsuccessful probe count.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.AffineSeed`, `boolDot`, `ofBits`,
  `affineBitHash`, `threeQuarterKeyList`, `zeroKey`: Boolean affine hash family and explicit
  `3 / 4`-load key set.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCapacitatedPlaceable_tfae`: exact 3-way
  Hall–Hakimi equivalence for capacitated `(d, b)`-cuckoo hashing.
* `card_cuckooComponent_le_inducedEdgeCount_add_one`, `isCuckooPlaceable_iff_pseudoforest`,
  `isCuckooPlaceable_insert_iff`, `twoTableCuckoo_iff_card_le_add`: exact 4-way `(2, 1)`-cuckoo
  pseudoforest characterization, dynamic insertion dichotomy, and two-table specialization
  ([PaghRodler2004]).
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactKWiseSimpleTab_of_le_three`,
  `simpleTab_fourTuple_dichotomy`, `isExactFourWiseSimpleTab_iff`: exact `3`-wise independence,
  `4`-tuple `IsEvenQuad` dichotomy, and `4`-wise classification for simple tabulation.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeOccupiedList_perm`,
  `mem_linearProbeOccupiedList_of_overflow`, `threeQuarterKeyList_spec`,
  `affineBitHash_threeWise`, `affineBitHash_linearProbing_omega_log`: Knuth insertion-order
  invariance, cyclic overflow pigeonhole, exact `3`-wise independence of Boolean affine hashing,
  and `1 + (b - 3) / 256` average linear-probing probe lower bound.

## References

* [PaghRodler2004]
* [PaghPaghRuzic2009]
* [Thorup2013]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-! ### 1. Capacitated `(d, b)`-Cuckoo Hypergraph and Pseudoforest Equivalences -/

/-- Valid load-`≤ b` placement assigning each key `x : K` to one of `choices x` so every bucket
`v : V` receives at most `b` keys. -/
@[expose] def IsCapacitatedPlaceable {K V : Type*} [Fintype K] [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) : Prop :=
  ∃ place : K → V,
    (∀ x : K, place x ∈ choices x) ∧
    ∀ v : V, (Finset.univ.filter fun x : K => place x = v).card ≤ b

/-- Key-side Hall expansion for capacity `b`: every key subset `T` satisfies
`T.card ≤ b * (T.biUnion choices).card`. -/
@[expose] def SatisfiesKeyHall {K V : Type*} [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ T : Finset K, T.card ≤ b * (T.biUnion choices).card

/-- Bucket-side Hakimi density for capacity `b`: every bucket subset `U` wholly contains the choice
set of at most `b * U.card` keys. -/
@[expose] def SatisfiesBucketDensity {K V : Type*} [Fintype K] [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ U : Finset V, (Finset.univ.filter fun x : K => choices x ⊆ U).card ≤ b * U.card

/-- **Exact 3-Way `(d, b)`-Cuckoo Hypergraph Placement Characterization:** load-`≤ b` placement,
key-side Hall expansion, and bucket-side Hakimi density are pairwise equivalent for all `b : ℕ`. -/
theorem isCapacitatedPlaceable_tfae {K V : Type*} [Fintype K] [DecidableEq V]
    (b : ℕ) (choices : K → Finset V) :
    (IsCapacitatedPlaceable b choices ↔ SatisfiesKeyHall b choices) ∧
    (SatisfiesKeyHall b choices ↔ SatisfiesBucketDensity b choices) := by
  classical
  have h1 : IsCapacitatedPlaceable b choices ↔ SatisfiesKeyHall b choices := by
    let slots : K → Finset (V × Fin b) := fun x => choices x ×ˢ (Finset.univ : Finset (Fin b))
    have hbiUnion : ∀ T : Finset K,
        T.biUnion slots = T.biUnion choices ×ˢ (Finset.univ : Finset (Fin b)) := by
      intro T
      ext ⟨v, j⟩
      simp only [slots, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true]
    have hhall : SatisfiesKeyHall b choices ↔
        ∃ f : K → V × Fin b, Function.Injective f ∧ ∀ x, f x ∈ slots x := by
      rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' slots]
      refine forall_congr' fun T => ?_
      rw [hbiUnion T, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    rw [hhall]
    constructor
    · rintro ⟨place, hmem, hcap⟩
      let idx : ∀ v : V, {x : K // place x = v} ≃
          Fin (Finset.univ.filter fun x : K => place x = v).card := fun v =>
        (Equiv.subtypeEquivRight fun x => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]).trans
          (Finset.equivFin _)
      refine ⟨fun x => (place x, Fin.castLE (hcap (place x)) (idx (place x) ⟨x, rfl⟩)), ?_, ?_⟩
      · intro x y hxy
        have haux : ∀ (v₁ v₂ : V) (hx : place x = v₁) (hy : place y = v₂),
            v₁ = v₂ →
            Fin.castLE (hcap v₁) (idx v₁ ⟨x, hx⟩) = Fin.castLE (hcap v₂) (idx v₂ ⟨y, hy⟩) →
            x = y := by
          rintro v _ hx hy rfl hEq
          exact congrArg Subtype.val ((idx v).injective (Fin.castLE_injective (hcap v) hEq))
        exact haux (place x) (place y) rfl rfl (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
      · intro x
        simp only [slots, Finset.mem_product, Finset.mem_univ, and_true]
        exact hmem x
    · rintro ⟨f, hinj, hmem⟩
      refine ⟨fun x => (f x).1, fun x => (Finset.mem_product.mp (hmem x)).1, fun v => ?_⟩
      let S := Finset.univ.filter fun x : K => (f x).1 = v
      have hinjS : Set.InjOn (fun x : K => (f x).2) (S : Set K) := by
        intro x hx y hy h2
        have hx' : (f x).1 = v := (Finset.mem_filter.mp hx).2
        have hy' : (f y).1 = v := (Finset.mem_filter.mp hy).2
        exact hinj (Prod.ext (hx'.trans hy'.symm) h2)
      calc
        S.card = (S.image fun x : K => (f x).2).card :=
          (Finset.card_image_of_injOn hinjS).symm
        _ ≤ (Finset.univ : Finset (Fin b)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = b := by simp only [Finset.card_univ, Fintype.card_fin]
  have h2 : SatisfiesKeyHall b choices ↔ SatisfiesBucketDensity b choices := by
    constructor
    · intro hhall U
      let T := Finset.univ.filter fun x : K => choices x ⊆ U
      have hsub : T.biUnion choices ⊆ U := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨x, hx, hvx⟩
        exact (Finset.mem_filter.mp hx).2 hvx
      exact (hhall T).trans (Nat.mul_le_mul_left b (Finset.card_le_card hsub))
    · intro hdens T
      have hsub : T ⊆ Finset.univ.filter fun x : K => choices x ⊆ T.biUnion choices := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun v hv => ?_⟩
        exact Finset.mem_biUnion.mpr ⟨x, hx, hv⟩
      exact (Finset.card_le_card hsub).trans (hdens (T.biUnion choices))
  exact ⟨h1, h2⟩

/-- Standard `2`-choice `1`-slot cuckoo placeability under endpoint maps `h₀ h₁ : K → V` (allowing
self-loops and parallel edges). -/
@[expose] def IsCuckooPlaceable {K V : Type*} (h₀ h₁ : K → V) : Prop :=
  ∃ place : K → V, (∀ x : K, place x = h₀ x ∨ place x = h₁ x) ∧ Function.Injective place

/-- Underlying loopless adjacency of the cuckoo multigraph generated by `h₀ h₁ : K → V`. -/
@[expose] def cuckooSimpleGraph {K V : Type*} (h₀ h₁ : K → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ x : K, (h₀ x = u ∧ h₁ x = v) ∨ (h₀ x = v ∧ h₁ x = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hx => hx.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Computable one-step edge-neighborhood expansion of `S` in the cuckoo multigraph `(h₀, h₁)`. -/
@[expose] def cuckooStep {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.biUnion fun x : K =>
    if h₀ x ∈ S ∨ h₁ x ∈ S then {h₀ x, h₁ x} else ∅

/-- Computable connected-component vertex set of `v : V` in `cuckooSimpleGraph h₀ h₁`. -/
@[expose] def cuckooComponent {K V : Type*} [Fintype K] [Fintype V] [DecidableEq V]
    (h₀ h₁ : K → V) (v : V) : Finset V :=
  (cuckooStep h₀ h₁)^[Fintype.card V] {v}

/-- Number of cuckoo edges (keys in `K`, counted with multiplicity including self-loops and
parallel edges) completely contained inside `U : Finset V`. -/
@[expose] def inducedEdgeCount {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (U : Finset V) : ℕ :=
  (Finset.univ.filter fun x : K => h₀ x ∈ U ∧ h₁ x ∈ U).card

/-- A cuckoo multigraph `(h₀, h₁)` is a pseudoforest when every connected component spans at most
as many edges (with multiplicity) as vertices. -/
@[expose] def IsCuckooPseudoforest {K V : Type*} [Fintype K] [Fintype V] [DecidableEq V]
    (h₀ h₁ : K → V) : Prop :=
  ∀ v : V, inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) ≤ (cuckooComponent h₀ h₁ v).card

private lemma subset_cuckooStep {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) : S ⊆ cuckooStep h₀ h₁ S :=
  Finset.subset_union_left

private lemma mem_cuckooStep_iff {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) (w : V) :
    w ∈ cuckooStep h₀ h₁ S ↔ w ∈ S ∨ ∃ u ∈ S, (cuckooSimpleGraph h₀ h₁).Adj u w := by
  constructor
  · intro hw
    rcases Finset.mem_union.mp hw with hwS | hwU
    · exact Or.inl hwS
    · by_cases hwS : w ∈ S
      · exact Or.inl hwS
      · right
        rcases Finset.mem_biUnion.mp hwU with ⟨x, _, hwx⟩
        by_cases hx : h₀ x ∈ S ∨ h₁ x ∈ S
        · simp only [hx, ↓reduceIte] at hwx
          rcases hx with hx0 | hx1
          · refine ⟨h₀ x, hx0, fun h => hwS (h ▸ hx0), x, Or.inl ⟨rfl, ?_⟩⟩
            rcases Finset.mem_insert.mp hwx with rfl | hwx'
            · exact (hwS hx0).elim
            · exact (Finset.mem_singleton.mp hwx').symm
          · refine ⟨h₁ x, hx1, fun h => hwS (h ▸ hx1), x, Or.inr ⟨?_, rfl⟩⟩
            rcases Finset.mem_insert.mp hwx with hwx' | hwx'
            · exact hwx'.symm
            · exact (hwS ((Finset.mem_singleton.mp hwx') ▸ hx1)).elim
        · simp only [hx, ↓reduceIte] at hwx
          exact (Finset.notMem_empty w hwx).elim
  · rintro (hwS | ⟨u, huS, hne, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Finset.mem_union_left _ hwS
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
      simp only [huS, true_or, ↓reduceIte]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
      simp only [huS, or_true, ↓reduceIte]
      exact Finset.mem_insert_self _ _

private lemma cuckooStep_mono {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) {S T : Finset V} (hST : S ⊆ T) :
    cuckooStep h₀ h₁ S ⊆ cuckooStep h₀ h₁ T := by
  intro w hw
  rw [mem_cuckooStep_iff] at hw ⊢
  rcases hw with hwS | ⟨u, huS, hadj⟩
  · exact Or.inl (hST hwS)
  · exact Or.inr ⟨u, hST huS, hadj⟩

private lemma cuckooStep_iter_subset {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) {m n : ℕ} (hmn : m ≤ n) :
    (cuckooStep h₀ h₁)^[m] S ⊆ (cuckooStep h₀ h₁)^[n] S := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_cuckooStep h₀ h₁ _)

private lemma cuckooStep_iter_fixed_of_eq {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) {k n : ℕ}
    (hfix : cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) = (cuckooStep h₀ h₁)^[k] S)
    (hkn : k ≤ n) :
    (cuckooStep h₀ h₁)^[n] S = (cuckooStep h₀ h₁)^[k] S := by
  induction hkn with
  | refl => rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply', ih, hfix]

private lemma cuckooStep_iter_card_stabilizes {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) :
    cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S) =
      (cuckooStep h₀ h₁)^[Fintype.card V] S := by
  by_contra hne
  have hstep : ∀ k ≤ Fintype.card V,
      cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) ≠ (cuckooStep h₀ h₁)^[k] S := by
    intro k hk heq
    have hEq := cuckooStep_iter_fixed_of_eq h₀ h₁ S heq hk
    exact hne (by rw [hEq, heq])
  have hgrow : ∀ k ≤ Fintype.card V, k ≤ ((cuckooStep h₀ h₁)^[k] S).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k ≤ Fintype.card V := Nat.le_of_succ_le hk
      have hsub : (cuckooStep h₀ h₁)^[k] S ⊆ cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) :=
        subset_cuckooStep h₀ h₁ _
      have hssub : (cuckooStep h₀ h₁)^[k] S ⊂ cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[k] S) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (hstep k hk').symm⟩
      rw [Function.iterate_succ_apply']
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hk') (Finset.card_lt_card hssub))
  have hsubF : (cuckooStep h₀ h₁)^[Fintype.card V] S ⊂
      cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_cuckooStep h₀ h₁ _, Ne.symm hne⟩
  have hlt : Fintype.card V < (cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S)).card :=
    Nat.lt_of_le_of_lt (hgrow (Fintype.card V) le_rfl) (Finset.card_lt_card hsubF)
  have hle : (cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

private lemma mem_cuckooStep_iter_imp_reach {K V : Type*} [Fintype K] [DecidableEq V]
    (h₀ h₁ : K → V) (S : Finset V) (n : ℕ) {w : V} (hw : w ∈ (cuckooStep h₀ h₁)^[n] S) :
    ∃ u ∈ S, Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u w := by
  induction n generalizing w with
  | zero => exact ⟨w, hw, .refl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', mem_cuckooStep_iff] at hw
    rcases hw with hw' | ⟨z, hz, hadj⟩
    · exact ih hw'
    · rcases ih hz with ⟨u, huS, hreach⟩
      exact ⟨u, huS, hreach.tail hadj⟩

private lemma mem_cuckooStep_iter_card_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) (w : V) :
    w ∈ (cuckooStep h₀ h₁)^[Fintype.card V] S ↔
      ∃ u ∈ S, Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u w := by
  constructor
  · exact mem_cuckooStep_iter_imp_reach h₀ h₁ S (Fintype.card V)
  · rintro ⟨u, huS, hreach⟩
    induction hreach with
    | refl =>
      exact cuckooStep_iter_subset h₀ h₁ S (Nat.zero_le (Fintype.card V)) huS
    | tail _ hadj ih =>
      rw [← cuckooStep_iter_card_stabilizes h₀ h₁ S, mem_cuckooStep_iff]
      exact Or.inr ⟨_, ih, hadj⟩

private lemma mem_cuckooComponent_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (v w : V) :
    w ∈ cuckooComponent h₀ h₁ v ↔ Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj v w := by
  rw [cuckooComponent, mem_cuckooStep_iter_card_iff]
  simp only [Finset.mem_singleton, exists_eq_left]

private lemma self_mem_cuckooComponent {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (v : V) :
    v ∈ cuckooComponent h₀ h₁ v :=
  (mem_cuckooComponent_iff h₀ h₁ v v).mpr .refl

private lemma reach_symm {K V : Type*} (h₀ h₁ : K → V) {u v : V}
    (h : Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj u v) :
    Relation.ReflTransGen (cuckooSimpleGraph h₀ h₁).Adj v u := by
  induction h with
  | refl => exact .refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head hadj.symm ih

private lemma cuckooComponent_eq_of_mem {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) {u v : V}
    (h : u ∈ cuckooComponent h₀ h₁ v) :
    cuckooComponent h₀ h₁ u = cuckooComponent h₀ h₁ v := by
  have huv := (mem_cuckooComponent_iff h₀ h₁ v u).mp h
  ext w
  rw [mem_cuckooComponent_iff, mem_cuckooComponent_iff]
  exact ⟨fun huw => huv.trans huw, fun hvw => (reach_symm h₀ h₁ huv).trans hvw⟩

private lemma cuckooComponent_disjoint_of_ne {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) {u v : V}
    (hne : cuckooComponent h₀ h₁ u ≠ cuckooComponent h₀ h₁ v) :
    Disjoint (cuckooComponent h₀ h₁ u) (cuckooComponent h₀ h₁ v) := by
  refine Finset.disjoint_left.mpr fun w hwu hwv => hne ?_
  rw [← cuckooComponent_eq_of_mem h₀ h₁ hwu, cuckooComponent_eq_of_mem h₀ h₁ hwv]

private lemma cuckooComponent_edge_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (v : V) (x : K) :
    h₀ x ∈ cuckooComponent h₀ h₁ v ↔ h₁ x ∈ cuckooComponent h₀ h₁ v := by
  have hfix : cuckooStep h₀ h₁ (cuckooComponent h₀ h₁ v) = cuckooComponent h₀ h₁ v :=
    cuckooStep_iter_card_stabilizes h₀ h₁ {v}
  constructor
  · intro h0
    rw [← hfix]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
    simp only [h0, true_or, ↓reduceIte]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · intro h1
    rw [← hfix]
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
    simp only [h1, or_true, ↓reduceIte]
    exact Finset.mem_insert_self _ _

private lemma inducedEdgeCount_add_cuckooStep_card_le {K V : Type*}
    [Fintype K] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) :
    inducedEdgeCount h₀ h₁ S + (cuckooStep h₀ h₁ S).card ≤
      inducedEdgeCount h₀ h₁ (cuckooStep h₀ h₁ S) + S.card := by
  classical
  let S' := cuckooStep h₀ h₁ S
  let E := Finset.univ.filter fun x : K => h₀ x ∈ S ∧ h₁ x ∈ S
  let E' := Finset.univ.filter fun x : K => h₀ x ∈ S' ∧ h₁ x ∈ S'
  have hSsub : S ⊆ S' := subset_cuckooStep h₀ h₁ S
  have hEsub : E ⊆ E' := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, h0, h1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hSsub h0, hSsub h1⟩
  let pick : K → V := fun x => if h₀ x ∈ S then h₁ x else h₀ x
  have hcover : S' \ S ⊆ (E' \ E).image pick := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwS', hwS⟩
    have hstep := (mem_cuckooStep_iff h₀ h₁ S w).mp hwS'
    rcases hstep with hwS0 | ⟨u, huS, hne, x, hx⟩
    · exact (hwS hwS0).elim
    · have h0S' : h₀ x ∈ S' := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [huS, true_or, ↓reduceIte]; exact Finset.mem_insert_self _ _
        · simp only [huS, or_true, ↓reduceIte]; exact Finset.mem_insert_self _ _
      have h1S' : h₁ x ∈ S' := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [huS, true_or, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · simp only [huS, or_true, ↓reduceIte]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0S', h1S'⟩
      · intro hxE
        rcases Finset.mem_filter.mp hxE with ⟨_, h0, h1⟩
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hwS h1
        · exact hwS h0
      · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [pick, huS, ↓reduceIte]
        · simp only [pick, hwS, ↓reduceIte]
  have hdiff : (S' \ S).card ≤ (E' \ E).card :=
    (Finset.card_le_card hcover).trans Finset.card_image_le
  have hScard : S'.card = S.card + (S' \ S).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSsub]
  have hEcard : E'.card = E.card + (E' \ E).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hEsub]
  change E.card + S'.card ≤ E'.card + S.card
  omega

private lemma inducedEdgeCount_add_iter_card_le {K V : Type*}
    [Fintype K] [DecidableEq V] (h₀ h₁ : K → V) (S : Finset V) (n : ℕ) :
    inducedEdgeCount h₀ h₁ S + ((cuckooStep h₀ h₁)^[n] S).card ≤
      inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[n] S) + S.card := by
  induction n with
  | zero => simp only [Function.iterate_zero, id_eq, le_refl]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := inducedEdgeCount_add_cuckooStep_card_le h₀ h₁ ((cuckooStep h₀ h₁)^[n] S)
    omega

/-- Every connected component `C` satisfies `|C| ≤ |E[C]| + 1`, so each component of a cuckoo
pseudoforest is either a tree (`|E[C]| + 1 = |C|`) or unicyclic (`|E[C]| = |C|`). -/
theorem card_cuckooComponent_le_inducedEdgeCount_add_one {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (v : V) :
    (cuckooComponent h₀ h₁ v).card ≤
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) + 1 := by
  have h := inducedEdgeCount_add_iter_card_le h₀ h₁ {v} (Fintype.card V)
  rw [Finset.card_singleton] at h
  change inducedEdgeCount h₀ h₁ {v} + (cuckooComponent h₀ h₁ v).card ≤
    inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) + 1 at h
  omega

private lemma cuckooStep_iter_card_eq_biUnion_components {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (U : Finset V) :
    (cuckooStep h₀ h₁)^[Fintype.card V] U = (U.image (cuckooComponent h₀ h₁)).biUnion id := by
  ext w
  rw [mem_cuckooStep_iter_card_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, huU, hreach⟩
    exact ⟨cuckooComponent h₀ h₁ u, Finset.mem_image_of_mem _ huU,
      (mem_cuckooComponent_iff h₀ h₁ u w).mpr hreach⟩
  · rintro ⟨C, hC, hwC⟩
    rcases Finset.mem_image.mp hC with ⟨u, huU, rfl⟩
    exact ⟨u, huU, (mem_cuckooComponent_iff h₀ h₁ u w).mp hwC⟩

private lemma card_and_edgeCount_closure {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) (U : Finset V) :
    ((cuckooStep h₀ h₁)^[Fintype.card V] U).card =
      ∑ C ∈ U.image (cuckooComponent h₀ h₁), C.card ∧
    inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) =
      ∑ C ∈ U.image (cuckooComponent h₀ h₁), inducedEdgeCount h₀ h₁ C := by
  classical
  let comps := U.image (cuckooComponent h₀ h₁)
  have hdisj : (comps : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨u₂, _, rfl⟩
    exact cuckooComponent_disjoint_of_ne h₀ h₁ hne
  have hVcard : ((cuckooStep h₀ h₁)^[Fintype.card V] U).card = ∑ C ∈ comps, C.card := by
    rw [cuckooStep_iter_card_eq_biUnion_components, Finset.card_biUnion hdisj]
    rfl
  let E : Finset V → Finset K := fun A => Finset.univ.filter fun x : K => h₀ x ∈ A ∧ h₁ x ∈ A
  have hEeq : E ((cuckooStep h₀ h₁)^[Fintype.card V] U) = comps.biUnion E := by
    ext x
    rw [cuckooStep_iter_card_eq_biUnion_components, Finset.mem_biUnion]
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨C, hC, h0C⟩, _⟩
      rcases Finset.mem_image.mp hC with ⟨u, huU, rfl⟩
      exact ⟨cuckooComponent h₀ h₁ u, Finset.mem_image_of_mem _ huU, h0C,
        (cuckooComponent_edge_iff h₀ h₁ u x).mp h0C⟩
    · rintro ⟨C, hC, h0C, h1C⟩
      exact ⟨⟨C, hC, h0C⟩, ⟨C, hC, h1C⟩⟩
  have hEdisj : (comps : Set (Finset V)).PairwiseDisjoint E := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have h0₁ : h₀ x ∈ C₁ := (Finset.mem_filter.mp hx₁).2.1
    have h0₂ : h₀ x ∈ C₂ := (Finset.mem_filter.mp hx₂).2.1
    exact Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) h0₁ h0₂
  have hEcard : inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) =
      ∑ C ∈ comps, inducedEdgeCount h₀ h₁ C := by
    change (E ((cuckooStep h₀ h₁)^[Fintype.card V] U)).card = ∑ C ∈ comps, (E C).card
    rw [hEeq, Finset.card_biUnion hEdisj]
  exact ⟨hVcard, hEcard⟩

/-- **Exact 4-Way Cuckoo Multigraph Pseudoforest Theorem:** `IsCuckooPlaceable h₀ h₁` holds iff
key-side Hall holds iff every `U` has `|E[U]| ≤ |U|` iff `(h₀, h₁)` is a pseudoforest. -/
theorem isCuckooPlaceable_iff_pseudoforest {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V] (h₀ h₁ : K → V) :
    (IsCuckooPlaceable h₀ h₁ ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card) ∧
    (IsCuckooPlaceable h₀ h₁ ↔
      ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card) ∧
    (IsCuckooPlaceable h₀ h₁ ↔ IsCuckooPseudoforest h₀ h₁) := by
  classical
  let choices : K → Finset V := fun x => {h₀ x, h₁ x}
  have hcap : IsCuckooPlaceable h₀ h₁ ↔ IsCapacitatedPlaceable 1 choices := by
    constructor
    · rintro ⟨place, hmem, hinj⟩
      refine ⟨place, fun x => ?_, fun v => ?_⟩
      · simp only [choices, Finset.mem_insert, Finset.mem_singleton]
        exact hmem x
      · refine Finset.card_le_one.mpr fun x hx y hy => ?_
        exact hinj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · rintro ⟨place, hmem, hcard⟩
      refine ⟨place, fun x => ?_, fun x y hxy => ?_⟩
      · have hx := hmem x
        simp only [choices, Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx
      · exact Finset.card_le_one.mp (hcard (place x))
          x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
          y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy.symm⟩)
  have htfae := isCapacitatedPlaceable_tfae 1 choices
  have hkey : SatisfiesKeyHall 1 choices ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card := by
    refine forall_congr' fun T => ?_
    have hbi : T.biUnion choices = T.image h₀ ∪ T.image h₁ := by
      ext v
      simp only [choices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl | rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, hx, Or.inl rfl⟩
        · exact ⟨x, hx, Or.inr rfl⟩
    rw [hbi, Nat.one_mul]
  have hdens : SatisfiesBucketDensity 1 choices ↔
      ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card := by
    refine forall_congr' fun U => ?_
    have hflt : (Finset.univ.filter fun x : K => choices x ⊆ U) =
        Finset.univ.filter fun x : K => h₀ x ∈ U ∧ h₁ x ∈ U := by
      ext x
      simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [inducedEdgeCount, hflt, Nat.one_mul]
  have h1 : IsCuckooPlaceable h₀ h₁ ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card :=
    hcap.trans (htfae.1.trans hkey)
  have h2 : IsCuckooPlaceable h₀ h₁ ↔
      ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card :=
    hcap.trans (htfae.1.trans (htfae.2.trans hdens))
  have h3 : (∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card) ↔ IsCuckooPseudoforest h₀ h₁ := by
    constructor
    · intro hU v
      exact hU (cuckooComponent h₀ h₁ v)
    · intro hp U
      have hmono := inducedEdgeCount_add_iter_card_le h₀ h₁ U (Fintype.card V)
      rcases card_and_edgeCount_closure h₀ h₁ U with ⟨hVcard, hEcard⟩
      have hsum : inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) ≤
          ((cuckooStep h₀ h₁)^[Fintype.card V] U).card := by
        rw [hVcard, hEcard]
        refine Finset.sum_le_sum fun C hC => ?_
        rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
        exact hp u
      omega
  exact ⟨h1, h2, h2.trans h3⟩

/-- **Exact Dynamic Cuckoo Insertion Dichotomy:** inserting one fresh key with endpoints `(u, v)`
into a placeable cuckoo multigraph preserves placeability iff at least one of the components of `u`
and `v` is strictly unsaturated (`|E[C]| < |C|`). -/
theorem isCuckooPlaceable_insert_iff {K V : Type*}
    [Fintype K] [Fintype V] [DecidableEq V]
    {h₀ h₁ : K → V} (hplace : IsCuckooPlaceable h₀ h₁) (u v : V) :
    IsCuckooPlaceable (fun o : Option K => o.elim u h₀) (fun o : Option K => o.elim v h₁) ↔
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ u) < (cuckooComponent h₀ h₁ u).card ∨
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) < (cuckooComponent h₀ h₁ v).card := by
  classical
  let h₀' : Option K → V := fun o => o.elim u h₀
  let h₁' : Option K → V := fun o => o.elim v h₁
  have hdens : ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card :=
    (isCuckooPlaceable_iff_pseudoforest h₀ h₁).2.1.mp hplace
  have hedge_ins : ∀ U : Finset V,
      inducedEdgeCount h₀' h₁' U =
        inducedEdgeCount h₀ h₁ U + if u ∈ U ∧ v ∈ U then 1 else 0 := by
    intro U
    let S := Finset.univ.filter fun x : K => h₀ x ∈ U ∧ h₁ x ∈ U
    let S' := Finset.univ.filter fun o : Option K => h₀' o ∈ U ∧ h₁' o ∈ U
    have hcardSome : (S.image Option.some).card = S.card :=
      Finset.card_image_of_injective S (Option.some_injective K)
    by_cases huv : u ∈ U ∧ v ∈ U
    · have hS'eq : S' = insert none (S.image Option.some) := by
        ext o
        cases o with
        | none =>
          simp only [S', h₀', h₁', Option.elim_none, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, true_or, iff_true]
          exact huv
        | some x =>
          simp only [S', S, h₀', h₁', Option.elim_some, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
            Option.some.injEq, exists_eq_right]
      have hnotmem : none ∉ S.image Option.some := by
        simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, not_false_eq_true]
      change S'.card = S.card + if u ∈ U ∧ v ∈ U then 1 else 0
      simp only [huv, and_self, ↓reduceIte]
      rw [hS'eq, Finset.card_insert_of_notMem hnotmem, hcardSome]
    · have hS'eq : S' = S.image Option.some := by
        ext o
        cases o with
        | none =>
          simp only [S', h₀', h₁', Option.elim_none, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
          exact huv
        | some x =>
          simp only [S', S, h₀', h₁', Option.elim_some, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image, Option.some.injEq, exists_eq_right]
      change S'.card = S.card + if u ∈ U ∧ v ∈ U then 1 else 0
      simp only [huv, ↓reduceIte, Nat.add_zero]
      rw [hS'eq, hcardSome]
  rw [(isCuckooPlaceable_iff_pseudoforest h₀' h₁').2.1]
  constructor
  · intro hU
    let Cu := cuckooComponent h₀ h₁ u
    let Cv := cuckooComponent h₀ h₁ v
    have hUV := hU (Cu ∪ Cv)
    have huvMem : u ∈ Cu ∪ Cv ∧ v ∈ Cu ∪ Cv :=
      ⟨Finset.mem_union_left _ (self_mem_cuckooComponent h₀ h₁ u),
       Finset.mem_union_right _ (self_mem_cuckooComponent h₀ h₁ v)⟩
    rw [hedge_ins] at hUV
    simp only [huvMem, and_self, ↓reduceIte] at hUV
    by_cases heq : Cu = Cv
    · rw [heq, Finset.union_self] at hUV
      exact Or.inr (show inducedEdgeCount h₀ h₁ Cv < Cv.card by omega)
    · have hdisj : Disjoint Cu Cv := cuckooComponent_disjoint_of_ne h₀ h₁ heq
      have hVcard : (Cu ∪ Cv).card = Cu.card + Cv.card := Finset.card_union_of_disjoint hdisj
      have hEeq : inducedEdgeCount h₀ h₁ (Cu ∪ Cv) =
          inducedEdgeCount h₀ h₁ Cu + inducedEdgeCount h₀ h₁ Cv := by
        let Eu := Finset.univ.filter fun x : K => h₀ x ∈ Cu ∧ h₁ x ∈ Cu
        let Ev := Finset.univ.filter fun x : K => h₀ x ∈ Cv ∧ h₁ x ∈ Cv
        have hEdisj : Disjoint Eu Ev := by
          refine Finset.disjoint_left.mpr fun x hxu hxv => ?_
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_filter.mp hxu).2.1 (Finset.mem_filter.mp hxv).2.1
        have hEunion : (Finset.univ.filter fun x : K => h₀ x ∈ Cu ∪ Cv ∧ h₁ x ∈ Cu ∪ Cv) =
            Eu ∪ Ev := by
          ext x
          simp only [Eu, Ev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨h0 | h0, _⟩
            · exact Or.inl ⟨h0, (cuckooComponent_edge_iff h₀ h₁ u x).mp h0⟩
            · exact Or.inr ⟨h0, (cuckooComponent_edge_iff h₀ h₁ v x).mp h0⟩
          · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
            · exact ⟨Or.inl h0, Or.inl h1⟩
            · exact ⟨Or.inr h0, Or.inr h1⟩
        change (Finset.univ.filter fun x : K => h₀ x ∈ Cu ∪ Cv ∧ h₁ x ∈ Cu ∪ Cv).card =
          Eu.card + Ev.card
        rw [hEunion, Finset.card_union_of_disjoint hEdisj]
      have hCu := hdens Cu
      have hCv := hdens Cv
      change inducedEdgeCount h₀ h₁ Cu < Cu.card ∨ inducedEdgeCount h₀ h₁ Cv < Cv.card
      omega
  · intro hlt U
    rw [hedge_ins]
    by_cases huv : u ∈ U ∧ v ∈ U
    · simp only [huv, and_self, ↓reduceIte]
      have hmono := inducedEdgeCount_add_iter_card_le h₀ h₁ U (Fintype.card V)
      rcases card_and_edgeCount_closure h₀ h₁ U with ⟨hVcard, hEcard⟩
      have hstrict : inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) <
          ((cuckooStep h₀ h₁)^[Fintype.card V] U).card := by
        rw [hVcard, hEcard]
        rcases hlt with hltu | hltv
        · exact Finset.sum_lt_sum (fun C _ => hdens C)
            ⟨cuckooComponent h₀ h₁ u, Finset.mem_image_of_mem _ huv.1, hltu⟩
        · exact Finset.sum_lt_sum (fun C _ => hdens C)
            ⟨cuckooComponent h₀ h₁ v, Finset.mem_image_of_mem _ huv.2, hltv⟩
      omega
    · simp only [huv, ↓reduceIte, Nat.add_zero]
      exact hdens U

/-- **Bipartite Two-Table Specialization** ([PaghRodler2004]): two-table cuckoo placement holds iff
`∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card`. -/
theorem twoTableCuckoo_iff_card_le_add {K : Type*} [Finite K]
    {m₀ m₁ : ℕ} (h₀ : K → Fin m₀) (h₁ : K → Fin m₁) :
    IsCuckooPlaceable (fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
        (fun x : K => Sum.inr (h₁ x)) ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card := by
  have : Fintype K := Fintype.ofFinite K
  rw [(isCuckooPlaceable_iff_pseudoforest
    (fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
    (fun x : K => Sum.inr (h₁ x))).1]
  refine forall_congr' fun T => ?_
  have hdisj : Disjoint
      (T.image fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
      (T.image fun x : K => Sum.inr (h₁ x)) := by
    refine Finset.disjoint_left.mpr fun z hz0 hz1 => ?_
    rcases Finset.mem_image.mp hz0 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨y, _, hy⟩
    exact Sum.inl_ne_inr hy.symm
  have hcard_comp : ∀ {α : Type} [DecidableEq α] (f : K → α) (g : α → Fin m₀ ⊕ Fin m₁),
      Function.Injective g →
      (T.image fun x : K => g (f x)).card = (T.image f).card := by
    intro α _ f g hg
    have hcomp : (T.image fun x : K => g (f x)) = (T.image f).image g := by
      rw [Finset.image_image]
      rfl
    rw [hcomp, Finset.card_image_of_injective _ hg]
  rw [Finset.card_union_of_disjoint hdisj,
    hcard_comp h₀ Sum.inl Sum.inl_injective,
    hcard_comp h₁ Sum.inr Sum.inr_injective]

/-! ### 2. Simple Tabulation Exact `3`-Wise Independence and `4`-Tuple Dichotomy -/

/-- Simple tabulation evaluation summing character-table lookups across `Fin c` in `G`. -/
@[expose] def simpleTabEvalGroup {c : ℕ} {α G : Type*} [AddCommGroup G]
    (T : Fin c → α → G) (x : Fin c → α) : G :=
  ∑ i : Fin c, T i (x i)

/-- Exact uniform `k`-wise independence expressed via zero-`Real` fiber cardinalities. -/
@[expose] def IsExactKWiseSimpleTab (k c : ℕ) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ (x : Fin k → (Fin c → α)), Function.Injective x → ∀ y : Fin k → G,
    (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin k, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ k =
      Fintype.card (Fin c → α → G)

/-- Even-multiplicity (`XOR`-rectangle) predicate on four keys `x : Fin 4 → (Fin c → α)`. -/
@[expose] def IsEvenQuad {c : ℕ} {α : Type*} [DecidableEq α] (x : Fin 4 → (Fin c → α)) : Prop :=
  ∀ (i : Fin c) (a : α), Even (Finset.univ.filter fun r : Fin 4 => x r i = a).card

private lemma card_filter_addHom_eq {A B : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup B] [DecidableEq B]
    (φ : A →+ B) {H : Finset B}
    (hmem : ∀ a : A, φ a ∈ H) (hsurj : ∀ z ∈ H, ∃ a : A, φ a = z) (y : B) :
    (Finset.univ.filter fun a : A => φ a = y).card * H.card =
      if y ∈ H then Fintype.card A else 0 := by
  by_cases hy : y ∈ H
  · simp only [hy, ↓reduceIte]
    obtain ⟨a₀, ha₀⟩ := hsurj y hy
    have hconst : ∀ z ∈ H,
        (Finset.univ.filter fun a : A => φ a = z).card =
          (Finset.univ.filter fun a : A => φ a = y).card := by
      intro z hz
      obtain ⟨a₁, ha₁⟩ := hsurj z hz
      refine Finset.card_bij (fun a _ => a + (a₀ - a₁)) ?_ ?_ ?_
      · intro a ha
        have hfa : φ a = z := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, map_sub, hfa, ha₀, ha₁, add_sub_cancel]
      · intro a₁' _ a₂' _ heq
        exact add_right_cancel heq
      · intro b hb
        have hfb : φ b = y := (Finset.mem_filter.mp hb).2
        refine ⟨b + (a₁ - a₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_add, map_sub, hfb, ha₁, ha₀, add_sub_cancel]
        · rw [add_assoc, sub_add_sub_cancel, sub_self, add_zero]
    have hsum : ∑ z ∈ H, (Finset.univ.filter fun a : A => φ a = z).card = Fintype.card A := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise fun a _ => hmem a).symm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at hsum
    exact hsum
  · simp only [hy, ↓reduceIte]
    have hemp : (Finset.univ.filter fun a : A => φ a = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ heq
      exact hy (heq ▸ hmem a)
    rw [hemp, Finset.card_empty, Nat.zero_mul]

private lemma card_filter_addHom_surj {A B : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    (φ : A →+ B) (hsurj : Function.Surjective φ) (y : B) :
    (Finset.univ.filter fun a : A => φ a = y).card * Fintype.card B = Fintype.card A := by
  have h := card_filter_addHom_eq φ (H := Finset.univ)
    (fun _ => Finset.mem_univ _) (fun z _ => hsurj z) y
  simp only [Finset.card_univ, Finset.mem_univ, ↓reduceIte] at h
  exact h

private def simpleTabHom {k c : ℕ} {α G : Type*} [AddCommGroup G]
    (x : Fin k → (Fin c → α)) : (Fin c → α → G) →+ (Fin k → G) where
  toFun T r := simpleTabEvalGroup T (x r)
  map_zero' := by
    ext r
    simp only [simpleTabEvalGroup, Pi.zero_apply, Finset.sum_const_zero]
  map_add' T₁ T₂ := by
    ext r
    simp only [simpleTabEvalGroup, Pi.add_apply, Finset.sum_add_distrib]

private lemma exists_simpleTab_of_peeling {k c : ℕ} {α G : Type*}
    [AddCommGroup G] (x : Fin k → (Fin c → α))
    (S : Finset (Fin k))
    (hpeel : ∀ R ⊆ S, R.Nonempty →
      ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀)
    (y : Fin k → G) :
    ∃ T : Fin c → α → G, ∀ r ∈ S, simpleTabEvalGroup T (x r) = y r := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hn
    exact ⟨0, fun _ hr => (Finset.notMem_empty _ hr).elim⟩
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hr₀, i₀, huniq⟩ := hpeel S Finset.Subset.rfl hne
    have hcard : (S.erase r₀).card = n := by
      rw [Finset.card_erase_of_mem hr₀, hn, Nat.add_sub_cancel]
    obtain ⟨T', hT'⟩ := ih (S.erase r₀)
      (fun R hR => hpeel R (hR.trans (Finset.erase_subset r₀ S))) hcard
    let δ : G := y r₀ - simpleTabEvalGroup T' (x r₀)
    let T : Fin c → α → G := fun i a =>
      if i = i₀ ∧ a = x r₀ i₀ then T' i a + δ else T' i a
    refine ⟨T, fun r hr => ?_⟩
    by_cases hrr : r = r₀
    · subst hrr
      have hsum : simpleTabEvalGroup T (x r) = simpleTabEvalGroup T' (x r) + δ := by
        unfold simpleTabEvalGroup
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, T i (x r i) =
            ∑ i ∈ Finset.univ.erase i₀, T' i (x r i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp only [T, hne_i, false_and, ↓reduceIte]
        rw [hrest]
        simp only [T, and_self, ↓reduceIte]
        rw [add_right_comm]
      rw [hsum]
      simp only [δ, add_sub_cancel]
    · have hneq : x r i₀ ≠ x r₀ i₀ := huniq r hr hrr
      have hsame : simpleTabEvalGroup T (x r) = simpleTabEvalGroup T' (x r) := by
        unfold simpleTabEvalGroup
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = i₀
        · subst hi
          simp only [T, true_and, hneq, ↓reduceIte]
        · simp only [T, hi, false_and, ↓reduceIte]
      rw [hsame]
      exact hT' r (Finset.mem_erase.mpr ⟨hrr, hr⟩)

private lemma exists_unique_coord_of_card_le_three {k c : ℕ} {α : Type*}
    (hc : 1 ≤ c) {x : Fin k → (Fin c → α)} (hinj : Function.Injective x)
    {R : Finset (Fin k)} (hne : R.Nonempty) (hcard : R.card ≤ 3) :
    ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
  have h1le : 1 ≤ R.card := Finset.card_pos.mpr hne
  by_cases h1 : R.card = 1
  · obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨r₀, Finset.mem_singleton_self r₀, ⟨0, hc⟩, fun r hr hne' => ?_⟩
    exact (hne' (Finset.mem_singleton.mp hr)).elim
  · by_cases h2 : R.card = 2
    · obtain ⟨r₀, r₁, hne01, rfl⟩ := Finset.card_eq_two.mp h2
      have hne_x : x r₀ ≠ x r₁ := fun h => hne01 (hinj h)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_x
      refine ⟨r₀, Finset.mem_insert_self _ _, i₀, fun r hr hne' => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr1
      · exact (hne' rfl).elim
      · rw [Finset.mem_singleton.mp hr1]
        exact hi₀.symm
    · have h3 : R.card = 3 := by omega
      obtain ⟨r₀, r₁, r₂, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp h3
      have hne_x : x r₀ ≠ x r₁ := fun h => h01 (hinj h)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_x
      by_cases h20 : x r₂ i₀ = x r₀ i₀
      · refine ⟨r₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), i₀,
          fun r hr hne' => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hi₀
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact (hne' rfl).elim
          · rw [Finset.mem_singleton.mp hr'', h20]
            exact hi₀
      · refine ⟨r₀, Finset.mem_insert_self _ _, i₀, fun r hr hne' => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact (hne' rfl).elim
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact hi₀.symm
          · rw [Finset.mem_singleton.mp hr'']
            exact h20

/-- **Exact `k`-Wise Independence of Simple Tabulation for `k ≤ 3` and `1 ≤ c`** over every finite
additive commutative group `G` (`hc : 1 ≤ c` excludes the empty-sum failure at `k = 1, c = 0`). -/
theorem isExactKWiseSimpleTab_of_le_three {k c : ℕ} (hk : k ≤ 3) (hc : 1 ≤ c) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsExactKWiseSimpleTab k c α G := by
  intro x hinj y
  have hsurj : Function.Surjective (simpleTabHom (G := G) x) := by
    intro target
    obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ
      (fun R _ hne => exists_unique_coord_of_card_le_three hc hinj hne
        ((Finset.card_le_univ R).trans (by rw [Fintype.card_fin]; exact hk)))
      target
    exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
  have hcard := card_filter_addHom_surj (simpleTabHom (G := G) x) hsurj y
  have hflt : (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin k, simpleTabEvalGroup T (x r) = y r) =
      (Finset.univ.filter fun T : Fin c → α → G => simpleTabHom (G := G) x T = y) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simpleTabHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, funext_iff]
  rw [hflt]
  simpa only [Fintype.card_fun, Fintype.card_fin] using hcard

private lemma card_sum_zero_fin4 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (Finset.univ.filter fun y : Fin 4 → G => ∑ r : Fin 4, y r = 0).card = Fintype.card G ^ 3 := by
  let H := Finset.univ.filter fun y : Fin 4 → G => ∑ r : Fin 4, y r = 0
  have hbij : H.card = (Finset.univ : Finset (Fin 3 → G)).card := by
    refine Finset.card_bij (fun y _ i => y i.castSucc) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro y₁ hy₁ y₂ hy₂ hEq
      have h01 : ∑ r : Fin 4, y₁ r = 0 := (Finset.mem_filter.mp hy₁).2
      have h02 : ∑ r : Fin 4, y₂ r = 0 := (Finset.mem_filter.mp hy₂).2
      rw [Fin.sum_univ_castSucc] at h01 h02
      have hsum : ∑ i : Fin 3, y₁ i.castSucc = ∑ i : Fin 3, y₂ i.castSucc :=
        Finset.sum_congr rfl fun i _ => congrFun hEq i
      have hlast : y₁ (Fin.last 3) = y₂ (Fin.last 3) := by
        have h1 : y₁ (Fin.last 3) = -(∑ i : Fin 3, y₁ i.castSucc) := eq_neg_of_add_eq_zero_right h01
        have h2 : y₂ (Fin.last 3) = -(∑ i : Fin 3, y₂ i.castSucc) := eq_neg_of_add_eq_zero_right h02
        rw [h1, h2, hsum]
      ext r
      refine Fin.lastCases hlast (fun i => congrFun hEq i) r
    · intro w _
      refine ⟨Fin.snoc w (-(∑ i : Fin 3, w i)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]
      · ext i
        simp only [Fin.snoc_castSucc]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma nsmul_eq_zero_of_even_of_add_self {G : Type*} [AddCommGroup G]
    (hchar2 : ∀ g : G, g + g = 0) {n : ℕ} (hn : Even n) (g : G) : n • g = 0 := by
  rcases hn with ⟨m, rfl⟩
  rw [add_nsmul, hchar2]

/-- **Exact `4`-Tuple Independence Dichotomy for Simple Tabulation** (Pătraşcu and Thorup, 2012):
over any finite elementary abelian `2`-group `G`, an injective `4`-tuple `x` has exact uniform
fiber `|Tables| / |G| ^ 4` when `¬ IsEvenQuad x`, and collapses onto `∑ r, y r = 0` with exact
fiber `|Tables| / |G| ^ 3` when `IsEvenQuad x`. -/
theorem simpleTab_fourTuple_dichotomy {c : ℕ} {α G : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hchar2 : ∀ g : G, g + g = 0)
    {x : Fin 4 → (Fin c → α)} (hinj : Function.Injective x) :
    (¬ IsEvenQuad x → ∀ y : Fin 4 → G,
      (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 4 =
        Fintype.card (Fin c → α → G)) ∧
    (IsEvenQuad x →
      (∀ T : Fin c → α → G, ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0) ∧
      ∀ y : Fin 4 → G,
        (Finset.univ.filter fun T : Fin c → α → G =>
          ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 3 =
          if ∑ r : Fin 4, y r = 0 then Fintype.card (Fin c → α → G) else 0) := by
  have hc : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    have h01 : x 0 = x 1 := funext fun i => Fin.elim0 i
    exact (by decide : (0 : Fin 4) ≠ 1) (hinj h01)
  have hflt : ∀ y : Fin 4 → G,
      (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r) =
      (Finset.univ.filter fun T : Fin c → α → G => simpleTabHom (G := G) x T = y) := by
    intro y
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simpleTabHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, funext_iff]
  constructor
  · intro hnotEven y
    have hpeel : ∀ R ⊆ (Finset.univ : Finset (Fin 4)), R.Nonempty →
        ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
      intro R _ hne
      by_cases hle3 : R.card ≤ 3
      · exact exists_unique_coord_of_card_le_three hc hinj hne hle3
      · have hR4 : R.card = 4 := by
          have hle4 : R.card ≤ 4 := by
            simpa only [Fintype.card_fin] using Finset.card_le_univ R
          omega
        have hRuniv : R = Finset.univ :=
          Finset.eq_univ_of_card R (by rw [Fintype.card_fin]; exact hR4)
        subst hRuniv
        unfold IsEvenQuad at hnotEven
        push Not at hnotEven
        rcases hnotEven with ⟨i₀, a, hodd⟩
        let F := Finset.univ.filter fun r : Fin 4 => x r i₀ = a
        have hFle4 : F.card ≤ 4 := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ F
        have hFcases : F.card = 1 ∨ F.card = 3 := by
          rcases hodd with ⟨m, hm⟩
          change F.card = 2 * m + 1 at hm
          omega
        rcases hFcases with hF1 | hF3
        · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hF1
          have hxr₀ : x r₀ i₀ = a := by
            have hm : r₀ ∈ F := hr₀ ▸ Finset.mem_singleton_self r₀
            exact (Finset.mem_filter.mp hm).2
          refine ⟨r₀, Finset.mem_univ r₀, i₀, fun r _ hne' heq => hne' ?_⟩
          have hrF : r ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq.trans hxr₀⟩
          rw [hr₀] at hrF
          exact Finset.mem_singleton.mp hrF
        · have hFc : (Finset.univ \ F).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hF3]
          obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hFc
          have hr₀notF : r₀ ∉ F := by
            have hm : r₀ ∈ Finset.univ \ F := hr₀ ▸ Finset.mem_singleton_self r₀
            exact (Finset.mem_sdiff.mp hm).2
          have hxr₀ : x r₀ i₀ ≠ a := fun h =>
            hr₀notF (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, h⟩)
          refine ⟨r₀, Finset.mem_univ r₀, i₀, fun r _ hne' heq => hxr₀ ?_⟩
          have hrF : r ∈ F := by
            by_contra hrnotF
            have hm : r ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrnotF⟩
            rw [hr₀] at hm
            exact hne' (Finset.mem_singleton.mp hm)
          exact heq.symm.trans (Finset.mem_filter.mp hrF).2
    have hsurj : Function.Surjective (simpleTabHom (G := G) x) := by
      intro target
      obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ hpeel target
      exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
    rw [hflt y]
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      card_filter_addHom_surj (simpleTabHom (G := G) x) hsurj y
  · intro heven
    have hsumZero : ∀ T : Fin c → α → G, ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0 := by
      intro T
      unfold simpleTabEvalGroup
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hfib : ∑ r : Fin 4, T i (x r i) =
          ∑ a : α, ∑ r ∈ Finset.univ.filter fun r : Fin 4 => x r i = a, T i (x r i) := by
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hfib]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hconst : ∑ r ∈ Finset.univ.filter fun r : Fin 4 => x r i = a, T i (x r i) =
          ∑ _r ∈ Finset.univ.filter fun r : Fin 4 => x r i = a, T i a :=
        Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
      rw [hconst, Finset.sum_const]
      exact nsmul_eq_zero_of_even_of_add_self hchar2 (heven i a) (T i a)
    refine ⟨hsumZero, fun y => ?_⟩
    let H := Finset.univ.filter fun z : Fin 4 → G => ∑ r : Fin 4, z r = 0
    have hmemH : ∀ T : Fin c → α → G, simpleTabHom (G := G) x T ∈ H := by
      intro T
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsumZero T⟩
    have hsurjH : ∀ z ∈ H, ∃ T : Fin c → α → G, simpleTabHom (G := G) x T = z := by
      intro z hz
      have hsumz : ∑ r : Fin 4, z r = 0 := (Finset.mem_filter.mp hz).2
      let S3 : Finset (Fin 4) := Finset.univ.erase (Fin.last 3)
      have hS3card : S3.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x S3
        (fun R hR hne => exists_unique_coord_of_card_le_three hc hinj hne
          ((Finset.card_le_card hR).trans (by omega)))
        z
      refine ⟨T, funext fun r => ?_⟩
      by_cases hr : r = Fin.last 3
      · subst hr
        have hTsum := hsumZero T
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last 3))] at hTsum hsumz
        have hEqS3 : ∑ r ∈ S3, simpleTabEvalGroup T (x r) = ∑ r ∈ S3, z r :=
          Finset.sum_congr rfl hT
        change simpleTabEvalGroup T (x (Fin.last 3)) = z (Fin.last 3)
        rw [hEqS3] at hTsum
        exact add_right_cancel (hTsum.trans hsumz.symm)
      · exact hT r (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
    have hcard := card_filter_addHom_eq (simpleTabHom (G := G) x) hmemH hsurjH y
    rw [card_sum_zero_fin4] at hcard
    rw [hflt y]
    simpa only [H, Finset.mem_filter, Finset.mem_univ, true_and] using hcard

/-- **Exact `4`-Wise Classification:** for `2 ≤ Fintype.card G` with `∀ g : G, g + g = 0`, simple
tabulation on `Fin c → α` is `4`-wise independent iff `c ≤ 1 ∨ Fintype.card α ≤ 1`. -/
theorem isExactFourWiseSimpleTab_iff {c : ℕ} {α G : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hchar2 : ∀ g : G, g + g = 0) (hG : 2 ≤ Fintype.card G) :
    IsExactKWiseSimpleTab 4 c α G ↔ c ≤ 1 ∨ Fintype.card α ≤ 1 := by
  constructor
  · intro h4
    by_contra h
    push Not at h
    rcases h with ⟨hc2, hα2⟩
    have hαlt : 1 < Fintype.card α := by omega
    obtain ⟨a₀, a₁, hne_a⟩ := Fintype.one_lt_card_iff.mp hαlt
    let x : Fin 4 → (Fin c → α) := fun r i =>
      match r.val with
      | 0 => a₀
      | 1 => if i.val = 0 then a₁ else a₀
      | 2 => if i.val = 1 then a₁ else a₀
      | _ => if i.val = 0 ∨ i.val = 1 then a₁ else a₀
    have hinj : Function.Injective x := by
      intro r s hrs
      have h0 : x r ⟨0, by omega⟩ = x s ⟨0, by omega⟩ := congrFun hrs ⟨0, by omega⟩
      have h1 : x r ⟨1, by omega⟩ = x s ⟨1, by omega⟩ := congrFun hrs ⟨1, by omega⟩
      fin_cases r <;> fin_cases s <;> simp only [x, ↓reduceIte, or_false, or_true,
        Nat.one_ne_zero, Nat.zero_ne_one] at h0 h1 <;>
        first | rfl | exact (hne_a h0).elim | exact (hne_a h0.symm).elim |
          exact (hne_a h1).elim | exact (hne_a h1.symm).elim
    have heven_bool : ∀ (f : Fin 4 → Bool) (a : α),
        (Finset.univ.filter fun r : Fin 4 => f r = true).card = 2 →
        Even (Finset.univ.filter fun r : Fin 4 => (if f r then a₁ else a₀) = a).card := by
      intro f a hf2
      by_cases ha1 : a = a₁
      · subst ha1
        have hflt : (Finset.univ.filter fun r : Fin 4 => (if f r then a else a₀) = a) =
            Finset.univ.filter fun r : Fin 4 => f r = true := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases f r
          · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
            exact hne_a
          · simp only [↓reduceIte]
        rw [hflt, hf2]
        exact ⟨1, rfl⟩
      · by_cases ha0 : a = a₀
        · subst ha0
          have hflt : (Finset.univ.filter fun r : Fin 4 => (if f r then a₁ else a) = a) =
              Finset.univ \ (Finset.univ.filter fun r : Fin 4 => f r = true) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            cases f r
            · simp only [Bool.false_eq_true, ↓reduceIte, not_false_eq_true]
            · simp only [↓reduceIte, not_true_eq_false, iff_false]
              exact hne_a.symm
          rw [hflt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hf2]
          exact ⟨1, rfl⟩
        · have hflt : (Finset.univ.filter fun r : Fin 4 => (if f r then a₁ else a₀) = a) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro r _
            cases f r <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact Ne.symm ha0
            · exact Ne.symm ha1
          rw [hflt, Finset.card_empty]
          exact ⟨0, rfl⟩
    have heven : IsEvenQuad x := by
      intro i a
      by_cases hi0 : i.val = 0
      · have hfn : ∀ r : Fin 4, x r i = if decide (r = 1 ∨ r = 3) then a₁ else a₀ := by
          intro r
          fin_cases r <;> simp only [x, hi0, ↓reduceIte, true_or, Nat.zero_ne_one] <;> rfl
        simp only [hfn]
        exact heven_bool (fun r => decide (r = 1 ∨ r = 3)) a (by decide)
      · by_cases hi1 : i.val = 1
        · have hfn : ∀ r : Fin 4, x r i = if decide (r = 2 ∨ r = 3) then a₁ else a₀ := by
            intro r
            fin_cases r <;> simp only [x, hi1, ↓reduceIte, or_true, Nat.one_ne_zero] <;> rfl
          simp only [hfn]
          exact heven_bool (fun r => decide (r = 2 ∨ r = 3)) a (by decide)
        · by_cases ha0 : a = a₀
          · subst ha0
            have hflt : (Finset.univ.filter fun r : Fin 4 => x r i = a) = Finset.univ := by
              ext r
              fin_cases r <;> simp only [x, hi0, hi1, or_self, ↓reduceIte, Finset.mem_filter,
                Finset.mem_univ, true_and]
            rw [hflt, Finset.card_univ, Fintype.card_fin]
            exact ⟨2, rfl⟩
          · have hflt : (Finset.univ.filter fun r : Fin 4 => x r i = a) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro r _
              fin_cases r <;> simp only [x, hi0, hi1, or_self, ↓reduceIte] <;> exact Ne.symm ha0
            rw [hflt, Finset.card_empty]
            exact ⟨0, rfl⟩
    have hGlt : 1 < Fintype.card G := by omega
    obtain ⟨g₁, g₂, hne_g⟩ := Fintype.one_lt_card_iff.mp hGlt
    have hne0 : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne_g
    let y : Fin 4 → G := fun r => if r = 0 then g₁ - g₂ else 0
    have hysum : ∑ r : Fin 4, y r ≠ 0 := by
      have hsum : ∑ r : Fin 4, y r = g₁ - g₂ := by
        rw [Fin.sum_univ_four]
        simp only [y, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero]
      rw [hsum]
      exact hne0
    have hdich := ((simpleTab_fourTuple_dichotomy hchar2 hinj).2 heven).2 y
    simp only [hysum, ↓reduceIte] at hdich
    have hpow_pos : 0 < Fintype.card G ^ 3 := Nat.pow_pos (by omega)
    have hcard0 : (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card = 0 := by
      rcases Nat.mul_eq_zero.mp hdich with h0 | h0
      · exact h0
      · omega
    have h4y := h4 x hinj y
    rw [hcard0, Nat.zero_mul] at h4y
    have hdom_pos : 0 < Fintype.card (Fin c → α → G) := by
      rw [Fintype.card_fun, Fintype.card_fun]
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    omega
  · intro hcase x hinj y
    have hcard_le : 4 ≤ Fintype.card α ^ c := by
      have h := Fintype.card_le_of_injective x hinj
      simpa only [Fintype.card_fin, Fintype.card_fun] using h
    rcases hcase with hc1 | hα1
    · have hcEq : c = 1 := by
        by_contra hne
        have hc0 : c = 0 := by omega
        rw [hc0, pow_zero] at hcard_le
        omega
      subst hcEq
      have hnotEven : ¬ IsEvenQuad x := by
        intro heven
        have hflt : (Finset.univ.filter fun r : Fin 4 => x r 0 = x 0 0) = {0} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hEq
            exact hinj (funext fun i => by
              have hi0 : i = 0 := Subsingleton.elim i 0
              rw [hi0]
              exact hEq)
          · rintro rfl
            rfl
        have h1 : Even (1 : ℕ) := by
          have := heven 0 (x 0 0)
          rwa [hflt, Finset.card_singleton] at this
        rcases h1 with ⟨m, hm⟩
        omega
      exact (simpleTab_fourTuple_dichotomy hchar2 hinj).1 hnotEven y
    · have hpow : Fintype.card α ^ c ≤ 1 := by
        calc
          Fintype.card α ^ c ≤ 1 ^ c := Nat.pow_le_pow_left hα1 c
          _ = 1 := one_pow c
      omega

/-! ### 3. Open-Addressed Linear Probing and `3`-Wise Independent `Ω(log₂ m)` Failure -/

/-- Cyclic slot offset `(start + off) mod m` in a table of size `m` (`[NeZero m]`). -/
@[expose] def cyclicSlot (m : ℕ) [NeZero m] (start : Fin m) (off : ℕ) : Fin m :=
  ⟨(start.val + off) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Bounded forward scan counting consecutive occupied slots starting at `start`. -/
@[expose] def skipOccupiedAux (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if cyclicSlot m start acc ∈ occ then skipOccupiedAux m occ start fuel (acc + 1) else acc

/-- Insert one raw hash slot `h : Fin m` into `occ` at the first unoccupied cyclic slot. -/
@[expose] def linearProbeInsertSlot (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (h : Fin m) : Finset (Fin m) :=
  insert (cyclicSlot m h (skipOccupiedAux m occ h m 0)) occ

/-- Sequentially insert a list of raw hash values into an empty table of size `m`. -/
@[expose] def linearProbeOccupiedList (m : ℕ) [NeZero m] (hs : List (Fin m)) : Finset (Fin m) :=
  hs.foldl (linearProbeInsertSlot m) ∅

private lemma cyclicSlot_zero (m : ℕ) [NeZero m] (start : Fin m) :
    cyclicSlot m start 0 = start := by
  ext
  simp only [cyclicSlot, Nat.add_zero, Nat.mod_eq_of_lt start.isLt]

private lemma cyclicSlot_add (m : ℕ) [NeZero m] (start : Fin m) (a b : ℕ) :
    cyclicSlot m start (a + b) = cyclicSlot m (cyclicSlot m start a) b := by
  ext
  simp only [cyclicSlot, Nat.mod_add_mod, Nat.add_assoc]

private lemma cyclicSlot_add_right_mod (m : ℕ) [NeZero m] (start : Fin m) (a : ℕ) :
    cyclicSlot m start (a + m) = cyclicSlot m start a := by
  ext
  simp only [cyclicSlot, ← Nat.add_assoc, Nat.add_mod_right]

private lemma cyclicSlot_injOn (m : ℕ) [NeZero m] (start : Fin m) {j₁ j₂ : ℕ}
    (h₁ : j₁ < m) (h₂ : j₂ < m) (heq : cyclicSlot m start j₁ = cyclicSlot m start j₂) :
    j₁ = j₂ := by
  have hval : (start.val + j₁) % m = (start.val + j₂) % m := congrArg Fin.val heq
  have hs := start.isLt
  have hq₁ : (start.val + j₁) / m ≤ 1 := by
    have : start.val + j₁ < 2 * m := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by omega))
  have hq₂ : (start.val + j₂) / m ≤ 1 := by
    have : start.val + j₂ < 2 * m := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr (by omega))
  have hd₁ := Nat.div_add_mod (start.val + j₁) m
  have hd₂ := Nat.div_add_mod (start.val + j₂) m
  have hq1_cases : (start.val + j₁) / m = 0 ∨ (start.val + j₁) / m = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp hq₁
  have hq2_cases : (start.val + j₂) / m = 0 ∨ (start.val + j₂) / m = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp hq₂
  rcases hq1_cases with hq1' | hq1' <;> rcases hq2_cases with hq2' | hq2' <;>
    simp only [hq1', Nat.mul_zero, Nat.mul_one, Nat.zero_add] at hd₁ <;>
    simp only [hq2', Nat.mul_zero, Nat.mul_one, Nat.zero_add] at hd₂ <;> omega

private lemma cyclicSlot_surj (m : ℕ) [NeZero m] (start s : Fin m) :
    ∃ j < m, cyclicSlot m start j = s := by
  have hs := start.isLt
  have hss := s.isLt
  by_cases h : start.val ≤ s.val
  · refine ⟨s.val - start.val, by omega, ?_⟩
    ext
    simp only [cyclicSlot]
    have hsum : start.val + (s.val - start.val) = s.val := by omega
    rw [hsum, Nat.mod_eq_of_lt s.isLt]
  · refine ⟨m + s.val - start.val, by omega, ?_⟩
    ext
    simp only [cyclicSlot]
    have hsum : start.val + (m + s.val - start.val) = s.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

private lemma skipOccupiedAux_spec (m : ℕ) [NeZero m] (occ : Finset (Fin m)) (start : Fin m)
    (fuel acc : ℕ) :
    let k := skipOccupiedAux m occ start fuel acc
    acc ≤ k ∧ k ≤ acc + fuel ∧
    (∀ j, acc ≤ j → j < k → cyclicSlot m start j ∈ occ) ∧
    (k < acc + fuel → cyclicSlot m start k ∉ occ) := by
  induction fuel generalizing acc with
  | zero =>
    refine ⟨le_rfl, Nat.le_add_right acc 0, fun j hj1 hj2 => ?_, fun h => ?_⟩
    · change j < acc at hj2; omega
    · change acc < acc + 0 at h; omega
  | succ fuel ih =>
    by_cases hmem : cyclicSlot m start acc ∈ occ
    · have hrec : skipOccupiedAux m occ start (fuel + 1) acc =
          skipOccupiedAux m occ start fuel (acc + 1) := by
        simp only [skipOccupiedAux, hmem, ↓reduceIte]
      rcases ih (acc + 1) with ⟨h1, h2, h3, h4⟩
      rw [hrec]
      refine ⟨by omega, by omega, fun j hj1 hj2 => ?_, fun hlt => h4 (by omega)⟩
      by_cases hja : j = acc
      · exact hja ▸ hmem
      · exact h3 j (by omega) hj2
    · have hrec : skipOccupiedAux m occ start (fuel + 1) acc = acc := by
        simp only [skipOccupiedAux, hmem, ↓reduceIte]
      rw [hrec]
      exact ⟨le_rfl, by omega, fun j hj1 hj2 => by omega, fun _ => hmem⟩

private lemma skipOccupiedAux_eq_of_first_free (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) {d : ℕ} (hd : d < m) (hfree : cyclicSlot m start d ∉ occ)
    (hprev : ∀ j < d, cyclicSlot m start j ∈ occ) :
    skipOccupiedAux m occ start m 0 = d := by
  rcases skipOccupiedAux_spec m occ start m 0 with ⟨_, hle, hocc, hnot⟩
  by_contra hne
  by_cases hlt : skipOccupiedAux m occ start m 0 < d
  · exact hnot (by omega) (hprev _ hlt)
  · exact hfree (hocc d (Nat.zero_le d) (by omega))

private lemma skipOccupiedAux_lt_of_card_lt (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) (hcard : occ.card < m) :
    let d := skipOccupiedAux m occ start m 0
    d < m ∧ cyclicSlot m start d ∉ occ ∧ ∀ j < d, cyclicSlot m start j ∈ occ := by
  have hex : ∃ s : Fin m, s ∉ occ := by
    by_contra hall
    push Not at hall
    have huniv : occ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨s, hs⟩ := hex
  obtain ⟨j₀, hj₀, rfl⟩ := cyclicSlot_surj m start s
  rcases skipOccupiedAux_spec m occ start m 0 with ⟨_, hle, hocc, hnot⟩
  have hlt : skipOccupiedAux m occ start m 0 < m := by
    by_contra hge
    have heq : skipOccupiedAux m occ start m 0 = m := by omega
    exact hs (hocc j₀ (Nat.zero_le j₀) (by omega))
  exact ⟨hlt, hnot (by omega), fun j hj => hocc j (Nat.zero_le j) hj⟩

private lemma le_skipOccupiedAux_of_forall_mem (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (start : Fin m) {t : ℕ} (ht : t ≤ m) (hmem : ∀ j < t, cyclicSlot m start j ∈ occ) :
    t ≤ skipOccupiedAux m occ start m 0 := by
  rcases skipOccupiedAux_spec m occ start m 0 with ⟨_, hle, _, hnot⟩
  by_contra hlt
  have hltm : skipOccupiedAux m occ start m 0 < m := by omega
  exact hnot (by omega) (hmem _ (by omega))

private lemma linearProbeInsertSlot_comm (m : ℕ) [NeZero m] (occ : Finset (Fin m))
    (hcard : occ.card + 2 ≤ m) (a b : Fin m) :
    linearProbeInsertSlot m (linearProbeInsertSlot m occ a) b =
      linearProbeInsertSlot m (linearProbeInsertSlot m occ b) a := by
  have hcard1 : occ.card < m := by omega
  rcases skipOccupiedAux_lt_of_card_lt m occ a hcard1 with ⟨da_lt, ha_free, ha_prev⟩
  rcases skipOccupiedAux_lt_of_card_lt m occ b hcard1 with ⟨db_lt, hb_free, hb_prev⟩
  set da := skipOccupiedAux m occ a m 0
  set db := skipOccupiedAux m occ b m 0
  set sa := cyclicSlot m a da
  set sb := cyclicSlot m b db
  by_cases hs : sa = sb
  · have hocc1_card : (insert sa occ).card < m := by
      rw [Finset.card_insert_of_notMem ha_free]
      omega
    rcases skipOccupiedAux_lt_of_card_lt m (insert sa occ) sa hocc1_card with
      ⟨ds_lt, hs_free, hs_prev⟩
    set ds := skipOccupiedAux m (insert sa occ) sa m 0
    have hstep_from : ∀ (x : Fin m) (dx : ℕ), dx < m → cyclicSlot m x dx = sa →
        (∀ j < dx, cyclicSlot m x j ∈ occ) →
        cyclicSlot m x (skipOccupiedAux m (insert sa occ) x m 0) = cyclicSlot m sa ds := by
      intro x dx hdx hxeq hxprev
      have hsum_lt : dx + ds < m := by
        by_contra hge
        have hr_lt : dx + ds - m < dx := by omega
        have heq_r : cyclicSlot m sa ds = cyclicSlot m x (dx + ds - m) := by
          rw [← hxeq, ← cyclicSlot_add]
          have hadd : dx + ds = (dx + ds - m) + m := by omega
          conv_lhs => rw [hadd, cyclicSlot_add_right_mod]
        exact hs_free (heq_r.symm ▸ Finset.mem_insert_of_mem (hxprev _ hr_lt))
      have hskip : skipOccupiedAux m (insert sa occ) x m 0 = dx + ds := by
        refine skipOccupiedAux_eq_of_first_free m (insert sa occ) x hsum_lt ?_ ?_
        · rw [cyclicSlot_add, hxeq]; exact hs_free
        · intro j hj
          by_cases hjx : j < dx
          · exact Finset.mem_insert_of_mem (hxprev j hjx)
          · have hj' : j = dx + (j - dx) := by omega
            rw [hj', cyclicSlot_add, hxeq]
            exact hs_prev (j - dx) (by omega)
      rw [hskip, cyclicSlot_add, hxeq]
    have hba := hstep_from b db db_lt hs.symm hb_prev
    have hab := hstep_from a da da_lt rfl ha_prev
    unfold linearProbeInsertSlot
    change insert (cyclicSlot m b (skipOccupiedAux m (insert sa occ) b m 0)) (insert sa occ) =
      insert (cyclicSlot m a (skipOccupiedAux m (insert sb occ) a m 0)) (insert sb occ)
    rw [← hs, hba, hab]
  · have hb_skip : skipOccupiedAux m (insert sa occ) b m 0 = db := by
      refine skipOccupiedAux_eq_of_first_free m (insert sa occ) b db_lt ?_ ?_
      · intro hmem
        rcases Finset.mem_insert.mp hmem with hEq | hocc'
        · exact hs hEq.symm
        · exact hb_free hocc'
      · intro j hj
        exact Finset.mem_insert_of_mem (hb_prev j hj)
    have ha_skip : skipOccupiedAux m (insert sb occ) a m 0 = da := by
      refine skipOccupiedAux_eq_of_first_free m (insert sb occ) a da_lt ?_ ?_
      · intro hmem
        rcases Finset.mem_insert.mp hmem with hEq | hocc'
        · exact hs hEq
        · exact ha_free hocc'
      · intro j hj
        exact Finset.mem_insert_of_mem (ha_prev j hj)
    unfold linearProbeInsertSlot
    change insert (cyclicSlot m b (skipOccupiedAux m (insert sa occ) b m 0)) (insert sa occ) =
      insert (cyclicSlot m a (skipOccupiedAux m (insert sb occ) a m 0)) (insert sb occ)
    rw [hb_skip, ha_skip]
    exact Finset.insert_comm sb sa occ

private lemma foldl_linearProbeInsertSlot_perm (m : ℕ) [NeZero m]
    {hs₁ hs₂ : List (Fin m)} (hp : hs₁.Perm hs₂) :
    ∀ occ : Finset (Fin m), occ.card + hs₁.length ≤ m →
      hs₁.foldl (linearProbeInsertSlot m) occ = hs₂.foldl (linearProbeInsertSlot m) occ := by
  induction hp with
  | nil => intro _ _; rfl
  | cons x _ ih =>
    intro occ hlen
    simp only [List.foldl_cons]
    refine ih (linearProbeInsertSlot m occ x) ?_
    have hcard : (linearProbeInsertSlot m occ x).card ≤ occ.card + 1 := Finset.card_insert_le _ _
    simp only [List.length_cons] at hlen
    omega
  | swap x y l =>
    intro occ hlen
    simp only [List.foldl_cons]
    simp only [List.length_cons] at hlen
    rw [linearProbeInsertSlot_comm m occ (by omega) y x]
  | trans hp₁ _ ih₁ ih₂ =>
    intro occ hlen
    rw [ih₁ occ hlen, ih₂ occ (hp₁.length_eq ▸ hlen)]

/-- **Knuth Insertion-Order Invariance:** permuting `hs` preserves `linearProbeOccupiedList`. -/
theorem linearProbeOccupiedList_perm (m : ℕ) [NeZero m] {hs₁ hs₂ : List (Fin m)}
    (hp : hs₁.Perm hs₂) (hlen : hs₁.length ≤ m) :
    linearProbeOccupiedList m hs₁ = linearProbeOccupiedList m hs₂ :=
  foldl_linearProbeInsertSlot_perm m hp ∅
    (by simpa only [Finset.card_empty, Nat.zero_add] using hlen)

private lemma subset_foldl_linearProbeInsertSlot (m : ℕ) [NeZero m]
    (hs : List (Fin m)) (occ : Finset (Fin m)) :
    occ ⊆ hs.foldl (linearProbeInsertSlot m) occ := by
  induction hs generalizing occ with
  | nil => exact Finset.Subset.rfl
  | cons h rest ih =>
    simp only [List.foldl_cons]
    exact (Finset.subset_insert _ _).trans (ih _)

/-- **Cyclic-Interval Overflow Pigeonhole Lemma:** if at least `a + extra` hashes land in the
cyclic interval of length `a` at `start` (`a + extra ≤ m`, `hs.length < m`), then every overflow
slot `cyclicSlot m start (a + j)` (`j < extra`) is occupied. -/
theorem mem_linearProbeOccupiedList_of_overflow (m : ℕ) [NeZero m]
    (hs : List (Fin m)) (start : Fin m) {a extra : ℕ}
    (hcap : a + extra ≤ m) (hlen : hs.length < m)
    (hover : a + extra ≤
      (hs.filter fun h => decide (h ∈ (Finset.range a).image (cyclicSlot m start))).length)
    {j : ℕ} (hj : j < extra) :
    cyclicSlot m start (a + j) ∈ linearProbeOccupiedList m hs := by
  by_contra hnot
  let I := (Finset.range a).image (cyclicSlot m start)
  let W := (Finset.range (a + j)).image (cyclicSlot m start)
  let slot := cyclicSlot m start (a + j)
  have hinv : ∀ (l : List (Fin m)) (occ : Finset (Fin m)),
      occ.card + l.length ≤ m → slot ∉ l.foldl (linearProbeInsertSlot m) occ →
      (occ ∩ W).card + (l.filter fun h => decide (h ∈ I)).length ≤
        (l.foldl (linearProbeInsertSlot m) occ ∩ W).card := by
    intro l
    induction l with
    | nil =>
      intro occ _ _
      simp only [List.filter_nil, List.length_nil, Nat.add_zero, List.foldl_nil, le_refl]
    | cons h rest ih =>
      intro occ hlen' hslot
      simp only [List.foldl_cons] at hslot ⊢
      have hcard_lt : occ.card < m := by simp only [List.length_cons] at hlen'; omega
      rcases skipOccupiedAux_lt_of_card_lt m occ h hcard_lt with ⟨dh_lt, hh_free, _⟩
      set dh := skipOccupiedAux m occ h m 0
      set sh := cyclicSlot m h dh
      have hocc'_card : (linearProbeInsertSlot m occ h).card = occ.card + 1 :=
        Finset.card_insert_of_notMem hh_free
      have hih := ih (linearProbeInsertSlot m occ h)
        (by simp only [List.length_cons] at hlen'; omega) hslot
      have hslot_not_occ' : slot ∉ linearProbeInsertSlot m occ h := fun hm =>
        hslot (subset_foldl_linearProbeInsertSlot m rest _ hm)
      by_cases hhI : h ∈ I
      · rcases Finset.mem_image.mp hhI with ⟨t, ht, rfl⟩
        have ht_lt : t < a := Finset.mem_range.mp ht
        have hslot_not_occ : slot ∉ occ := fun hm =>
          hslot_not_occ' (Finset.mem_insert_of_mem hm)
        have hδ_lt : a + j - t < m := by omega
        have hdh_le : dh ≤ a + j - t := by
          by_contra hgt
          have hmem_δ : cyclicSlot m (cyclicSlot m start t) (a + j - t) ∈ occ :=
            (skipOccupiedAux_lt_of_card_lt m occ (cyclicSlot m start t) hcard_lt).2.2
              (a + j - t) (by omega)
          rw [← cyclicSlot_add] at hmem_δ
          have hsum : t + (a + j - t) = a + j := by omega
          rw [hsum] at hmem_δ
          exact hslot_not_occ hmem_δ
        have hdh_ne : dh ≠ a + j - t := by
          intro heq
          have hsh_eq : sh = slot := by
            simp only [sh, heq, ← cyclicSlot_add, slot]
            have hsum : t + (a + j - t) = a + j := by omega
            rw [hsum]
          exact hslot_not_occ' (hsh_eq ▸ Finset.mem_insert_self sh occ)
        have hsh_W : sh ∈ W := by
          refine Finset.mem_image.mpr ⟨t + dh, Finset.mem_range.mpr (by omega), ?_⟩
          exact cyclicSlot_add m start t dh
        have hcap_eq : linearProbeInsertSlot m occ (cyclicSlot m start t) ∩ W =
            insert sh (occ ∩ W) := by
          ext z
          simp only [linearProbeInsertSlot, sh, dh, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hz, hzW⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hz, hzW⟩
          · rintro (rfl | ⟨hz, hzW⟩)
            · exact ⟨Or.inl rfl, hsh_W⟩
            · exact ⟨Or.inr hz, hzW⟩
        have hnot_inter : sh ∉ occ ∩ W := fun hm => hh_free (Finset.mem_inter.mp hm).1
        have hinc : (linearProbeInsertSlot m occ (cyclicSlot m start t) ∩ W).card =
            (occ ∩ W).card + 1 := by
          rw [hcap_eq, Finset.card_insert_of_notMem hnot_inter]
        have hflt : ((cyclicSlot m start t :: rest).filter fun x => decide (x ∈ I)).length =
            (rest.filter fun x => decide (x ∈ I)).length + 1 := by
          rw [List.filter_cons]
          simp only [hhI, decide_true, ↓reduceIte, List.length_cons]
        rw [hflt]
        omega
      · have hflt : ((h :: rest).filter fun x => decide (x ∈ I)).length =
            (rest.filter fun x => decide (x ∈ I)).length := by
          rw [List.filter_cons]
          simp only [hhI, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hmono : (occ ∩ W).card ≤ (linearProbeInsertSlot m occ h ∩ W).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert _ _))
        rw [hflt]
        omega
  have hbound := hinv hs ∅ (by rw [Finset.card_empty, Nat.zero_add]; omega) hnot
  have hWcard : W.card ≤ a + j := (Finset.card_image_le).trans (by rw [Finset.card_range])
  have hleW : (linearProbeOccupiedList m hs ∩ W).card ≤ W.card :=
    Finset.card_le_card Finset.inter_subset_right
  simp only [Finset.empty_inter, Finset.card_empty, Nat.zero_add] at hbound
  change (hs.filter fun h => decide (h ∈ I)).length ≤
    (linearProbeOccupiedList m hs ∩ W).card at hbound
  change a + extra ≤ (hs.filter fun h => decide (h ∈ I)).length at hover
  omega

/-- Unsuccessful probe count (`1` plus skipped occupied slots) for query `q` after `keys`. -/
@[expose] def linearProbingProbes {K : Type*} (m : ℕ) [NeZero m]
    (h : K → Fin m) (keys : List K) (q : K) : ℕ :=
  skipOccupiedAux m (linearProbeOccupiedList m (keys.map h)) (h q) m 0 + 1

/-- Seed space `(A, c)` of the Boolean affine hash `(Fin b → Bool) → Fin (2 ^ b)`. -/
abbrev AffineSeed (b : ℕ) : Type := (Fin b → Fin b → Bool) × (Fin b → Bool)

/-- Standard Boolean inner product `⨁_i (a i ∧ x i)` over `Fin b`. -/
@[expose] def boolDot {b : ℕ} (a x : Fin b → Bool) : Bool :=
  (List.finRange b).foldl (fun acc i => xor acc (a i && x i)) false

/-- Binary decoding of `b` bits into `Fin (2 ^ b)`. -/
@[expose] def ofBits {b : ℕ} (f : Fin b → Bool) : Fin (2 ^ b) :=
  ⟨∑ i : Fin b, if f i then 2 ^ i.val else 0, by
    have hbd : ∀ (n : ℕ) (g : Fin n → Bool),
        (∑ i : Fin n, if g i then 2 ^ i.val else 0) < 2 ^ n := by
      intro n
      induction n with
      | zero => intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.pow_zero]; omega
      | succ n ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have hlt := ih (fun i => g i.castSucc)
        simp only [Fin.val_castSucc, Fin.val_last]
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        cases g (Fin.last n) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    exact hbd b f⟩

/-- Boolean affine hash `x ↦ ofBits (fun j => xor (boolDot (s.1 j) x) (s.2 j))`. -/
@[expose] def affineBitHash (b : ℕ) (s : AffineSeed b) (x : Fin b → Bool) : Fin (2 ^ b) :=
  ofBits fun j : Fin b => xor (boolDot (s.1 j) x) (s.2 j)

/-- Explicit duplicate-free key list of size `3 * 2 ^ (b - 2)` (load factor `3 / 4 < 1`),
excluding `zeroKey b`. -/
@[expose] def threeQuarterKeyList (b : ℕ) (hb : 2 ≤ b) : List (Fin b → Bool) :=
  (List.finRange (2 ^ b)).filterMap fun idx : Fin (2 ^ b) =>
    let x : Fin b → Bool := fun i => idx.val.testBit i.val
    if x ⟨0, by omega⟩ || x ⟨1, by omega⟩ then some x else none

/-- All-false query key `0 : Fin b → Bool` (absent from `threeQuarterKeyList b hb`). -/
@[expose] def zeroKey (b : ℕ) : Fin b → Bool := fun _ => false

private def toBits {b : ℕ} (idx : Fin (2 ^ b)) : Fin b → Bool :=
  fun i => idx.val.testBit i.val

private lemma testBit_ofBits {b : ℕ} (f : Fin b → Bool) (i : Fin b) :
    (ofBits f).val.testBit i.val = f i := by
  have hgen : ∀ (n : ℕ) (g : Fin n → Bool) (k : Fin n),
      (∑ j : Fin n, if g j then 2 ^ j.val else 0).testBit k.val = g k := by
    intro n
    induction n with
    | zero => intro _ k; exact Fin.elim0 k
    | succ n ih =>
      intro g k
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      set S := ∑ j : Fin n, if g j.castSucc then 2 ^ j.val else 0
      have hSlt : S < 2 ^ n := (ofBits (fun j : Fin n => g j.castSucc)).isLt
      by_cases hkn : k.val < n
      · have hk_eq : k = (⟨k.val, hkn⟩ : Fin n).castSucc := by ext; rfl
        rw [hk_eq]
        simp only [Fin.val_castSucc]
        cases hlast : g (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih (fun j => g j.castSucc) ⟨k.val, hkn⟩
        · simp only [↓reduceIte]
          have hpow : 2 ^ n = 2 ^ k.val * 2 ^ (n - k.val) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hkn)]
          have heven : 2 ∣ 2 ^ (n - k.val) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n - k.val by omega)
            rw [hm, Nat.pow_add, Nat.pow_one]
            exact Nat.dvd_mul_right 2 _
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (S + 2 ^ n) / 2 ^ k.val = S / 2 ^ k.val + 2 ^ (n - k.val) := by
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
          rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp heven, Nat.add_zero, Nat.mod_mod,
            ← Nat.testBit_eq_decide_div_mod_eq]
          exact ih (fun j => g j.castSucc) ⟨k.val, hkn⟩
      · have hkn_eq : k = Fin.last n := by ext; simp only [Fin.val_last]; omega
        subst hkn_eq
        simp only [Fin.val_last]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hlast : g (Fin.last n)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.div_eq_of_lt hSlt,
            Nat.zero_mod, Nat.zero_ne_one, decide_false]
        · simp only [↓reduceIte]
          have hdiv : (S + 2 ^ n) / 2 ^ n = 1 := by
            rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hSlt]
          rw [hdiv]
          decide
  exact hgen b f i

private lemma toBits_ofBits {b : ℕ} (f : Fin b → Bool) : toBits (ofBits f) = f :=
  funext (testBit_ofBits f)

private lemma ofBits_injective {b : ℕ} : Function.Injective (@ofBits b) :=
  Function.LeftInverse.injective (@toBits_ofBits b)

private lemma ofBits_bijective {b : ℕ} : Function.Bijective (@ofBits b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨ofBits_injective, by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]⟩

private lemma ofBits_toBits {b : ℕ} (idx : Fin (2 ^ b)) : ofBits (toBits idx) = idx := by
  obtain ⟨f, rfl⟩ := ofBits_bijective.2 idx
  rw [toBits_ofBits]

private lemma toBits_injective {b : ℕ} : Function.Injective (@toBits b) :=
  Function.LeftInverse.injective (@ofBits_toBits b)

private lemma card_filter_boolFun_eq {b : ℕ} (S : Finset (Fin b)) (vals : Fin b → Bool) :
    (Finset.univ.filter fun c : Fin b → Bool => ∀ i ∈ S, c i = vals i).card * 2 ^ S.card =
      2 ^ b := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Finset.card_empty, pow_zero, Nat.mul_one]
  | insert a S ha ih =>
    let F := Finset.univ.filter fun c : Fin b → Bool => ∀ i ∈ S, c i = vals i
    let F₀ := Finset.univ.filter fun c : Fin b → Bool => ∀ i ∈ insert a S, c i = vals i
    let F₁ := Finset.univ.filter fun c : Fin b → Bool =>
      c a = !vals a ∧ ∀ i ∈ S, c i = vals i
    have hdisj : Disjoint F₀ F₁ := by
      refine Finset.disjoint_left.mpr fun c hc0 hc1 => ?_
      have h0 : c a = vals a := (Finset.mem_filter.mp hc0).2 a (Finset.mem_insert_self a S)
      have h1 : c a = !vals a := (Finset.mem_filter.mp hc1).2.1
      rw [h0] at h1
      cases hv : vals a <;> rw [hv] at h1 <;> cases h1
    have hunion : F = F₀ ∪ F₁ := by
      ext c
      simp only [F, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert]
      constructor
      · intro hc
        by_cases hca : c a = vals a
        · refine Or.inl fun i hi => ?_
          rcases hi with rfl | hiS
          · exact hca
          · exact hc i hiS
        · refine Or.inr ⟨?_, hc⟩
          cases h1 : c a <;> cases h2 : vals a
          · exact (hca (h1.trans h2.symm)).elim
          · rfl
          · rfl
          · exact (hca (h1.trans h2.symm)).elim
      · rintro (hc | ⟨_, hc⟩)
        · exact fun i hi => hc i (Or.inr hi)
        · exact hc
    have hbij : F₀.card = F₁.card := by
      refine Finset.card_bij (fun c _ => Function.update c a (!vals a)) ?_ ?_ ?_
      · intro c hc
        have hcs := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self a (!vals a) c,
          fun i hi => ?_⟩
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        rw [Function.update_of_ne hne]
        exact hcs i (Finset.mem_insert_of_mem hi)
      · intro c₁ hc₁ c₂ hc₂ heq
        ext i
        by_cases hi : i = a
        · subst hi
          exact ((Finset.mem_filter.mp hc₁).2 i (Finset.mem_insert_self i S)).trans
            ((Finset.mem_filter.mp hc₂).2 i (Finset.mem_insert_self i S)).symm
        · have h := congrFun heq i
          rwa [Function.update_of_ne hi, Function.update_of_ne hi] at h
      · intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨hca, hcs⟩
        refine ⟨Function.update c a (vals a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hi => ?_⟩, ?_⟩
        · by_cases hia : i = a
          · subst hia
            exact Function.update_self i (vals i) c
          · rw [Function.update_of_ne hia]
            exact hcs i (Finset.mem_of_mem_insert_of_ne hi hia)
        · ext i
          by_cases hi : i = a
          · subst hi
            rw [Function.update_self, hca]
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    have hFcard : F.card = 2 * F₀.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
      omega
    rw [Finset.card_insert_of_notMem ha, pow_succ]
    change F₀.card * (2 ^ S.card * 2) = 2 ^ b
    have hcalc : F₀.card * (2 ^ S.card * 2) = F.card * 2 ^ S.card := by
      rw [hFcard]; ring
    rw [hcalc]
    exact ih

/-- `threeQuarterKeyList b hb` is duplicate-free, has length `3 * 2 ^ (b - 2)`, and omits `0`. -/
theorem threeQuarterKeyList_spec (b : ℕ) (hb : 2 ≤ b) :
    (threeQuarterKeyList b hb).Nodup ∧
    (threeQuarterKeyList b hb).length = 3 * 2 ^ (b - 2) ∧
    zeroKey b ∉ threeQuarterKeyList b hb := by
  have hnodup : (threeQuarterKeyList b hb).Nodup := by
    unfold threeQuarterKeyList
    refine List.Nodup.filterMap ?_ (List.nodup_finRange (2 ^ b))
    intro idx₁ idx₂ x h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ with hc₁
    · split_ifs at h₂ with hc₂
      · exact toBits_injective ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)
      · exact (Option.some_ne_none _ h₂.symm).elim
    · exact (Option.some_ne_none _ h₁.symm).elim
  have hmem_iff : ∀ x : Fin b → Bool,
      x ∈ threeQuarterKeyList b hb ↔ (x ⟨0, by omega⟩ || x ⟨1, by omega⟩) = true := by
    intro x
    unfold threeQuarterKeyList
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨idx, _, hsome⟩
      dsimp only at hsome
      by_cases hc : (toBits idx ⟨0, by omega⟩ || toBits idx ⟨1, by omega⟩) = true
      · change (if (toBits idx ⟨0, by omega⟩ || toBits idx ⟨1, by omega⟩) = true
          then some (toBits idx) else none) = some x at hsome
        simp only [hc, ↓reduceIte, Option.some.injEq] at hsome
        rw [← hsome]
        exact hc
      · change (if (toBits idx ⟨0, by omega⟩ || toBits idx ⟨1, by omega⟩) = true
          then some (toBits idx) else none) = some x at hsome
        simp only [hc, ↓reduceIte, reduceCtorEq] at hsome
    · intro hx
      refine ⟨ofBits x, List.mem_finRange _, ?_⟩
      change (if (toBits (ofBits x) ⟨0, by omega⟩ || toBits (ofBits x) ⟨1, by omega⟩) = true
        then some (toBits (ofBits x)) else none) = some x
      simp only [toBits_ofBits, hx, ↓reduceIte]
  have hnot0 : zeroKey b ∉ threeQuarterKeyList b hb := by
    rw [hmem_iff]
    simp only [zeroKey, Bool.or_self, Bool.false_eq_true, not_false_eq_true]
  have hlen : (threeQuarterKeyList b hb).length = 3 * 2 ^ (b - 2) := by
    rw [← List.toFinset_card_of_nodup hnodup]
    let A := (threeQuarterKeyList b hb).toFinset
    let B := Finset.univ.filter fun x : Fin b → Bool =>
      ∀ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin b)), x i = false
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun x hxA hxB => ?_
      have hx1 : (x ⟨0, by omega⟩ || x ⟨1, by omega⟩) = true :=
        (hmem_iff x).mp (List.mem_toFinset.mp hxA)
      have hxB' := (Finset.mem_filter.mp hxB).2
      have h0 : x ⟨0, by omega⟩ = false := hxB' _ (Finset.mem_insert_self _ _)
      have h1 : x ⟨1, by omega⟩ = false :=
        hxB' _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [h0, h1] at hx1
      cases hx1
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, List.mem_toFinset, hmem_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, iff_true]
      cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩
      · right
        rintro i (rfl | rfl)
        · exact h0
        · exact h1
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hS2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin b)).card = 2 := by
      rw [Finset.card_pair]
      intro heq
      have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
      exact Nat.zero_ne_one hval
    have hBcard : B.card * 4 = 2 ^ b := by
      have h := card_filter_boolFun_eq ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin b))
        (fun _ => false)
      rw [hS2] at h
      exact h
    have htot : A.card + B.card = 2 ^ b := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
      have hb_eq : b = (b - 2) + 2 := by omega
      conv_lhs => rw [hb_eq, Nat.pow_add]
      ring
    change A.card = 3 * 2 ^ (b - 2)
    omega
  exact ⟨hnodup, hlen, hnot0⟩

private def b2z (c : Bool) : ZMod 2 := if c then 1 else 0

private def z2b (z : ZMod 2) : Bool := decide (z = 1)

private lemma b2z_xor (c d : Bool) : b2z (xor c d) = b2z c + b2z d := by
  cases c <;> cases d <;> decide

private lemma b2z_and (c d : Bool) : b2z (c && d) = b2z c * b2z d := by
  cases c <;> cases d <;> decide

private lemma z2b_b2z (c : Bool) : z2b (b2z c) = c := by
  cases c <;> decide

private lemma b2z_z2b (z : ZMod 2) : b2z (z2b z) = z := by
  fin_cases z <;> rfl

private lemma b2z_injective : Function.Injective b2z :=
  Function.LeftInverse.injective z2b_b2z

private def vecOfBits {b : ℕ} (x : Fin b → Bool) : Fin b → ZMod 2 :=
  fun i => b2z (x i)

private def bitsOfVec {b : ℕ} (v : Fin b → ZMod 2) : Fin b → Bool :=
  fun i => z2b (v i)

private lemma bitsOfVec_vecOfBits {b : ℕ} (x : Fin b → Bool) : bitsOfVec (vecOfBits x) = x :=
  funext fun i => z2b_b2z (x i)

private lemma vecOfBits_bitsOfVec {b : ℕ} (v : Fin b → ZMod 2) : vecOfBits (bitsOfVec v) = v :=
  funext fun i => b2z_z2b (v i)

private lemma vecOfBits_injective {b : ℕ} : Function.Injective (@vecOfBits b) :=
  Function.LeftInverse.injective (@bitsOfVec_vecOfBits b)

private def z2Dot {b : ℕ} (u v : Fin b → ZMod 2) : ZMod 2 :=
  ∑ i : Fin b, u i * v i

private lemma b2z_boolDot {b : ℕ} (a x : Fin b → Bool) :
    b2z (boolDot a x) = z2Dot (vecOfBits a) (vecOfBits x) := by
  have hfold : ∀ (l : List (Fin b)) (init : Bool),
      b2z (l.foldl (fun acc i => xor acc (a i && x i)) init) =
        b2z init + (l.map fun i => b2z (a i) * b2z (x i)).sum := by
    intro l
    induction l with
    | nil =>
      intro init
      simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    | cons i rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, b2z_xor, b2z_and, add_assoc]
  unfold boolDot z2Dot vecOfBits
  rw [hfold (List.finRange b) false]
  have h0 : b2z false = 0 := rfl
  rw [h0, zero_add, ← Fin.sum_univ_def]

private lemma vecOfBits_toBits_affineBitHash {b : ℕ} (s : AffineSeed b) (x : Fin b → Bool)
    (j : Fin b) :
    vecOfBits (toBits (affineBitHash b s x)) j =
      z2Dot (vecOfBits (s.1 j)) (vecOfBits x) + b2z (s.2 j) := by
  unfold affineBitHash vecOfBits
  rw [toBits_ofBits, b2z_xor, b2z_boolDot]
  rfl

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

private lemma z2Dot_two_support {b : ℕ} {i₁ i₂ : Fin b} (hne : i₁ ≠ i₂)
    (c₁ c₂ : ZMod 2) (u : Fin b → ZMod 2) :
    z2Dot (fun i => if i = i₁ then c₁ else if i = i₂ then c₂ else 0) u =
      c₁ * u i₁ + c₂ * u i₂ := by
  unfold z2Dot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
      (if i = i₁ then c₁ else if i = i₂ then c₂ else 0) * u i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have h2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
      have h1 : i ≠ i₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp only [h1, h2, ↓reduceIte, zero_mul]
  rw [hrest, add_zero]
  simp only [↓reduceIte, hne.symm]

private lemma affineRowHom_surjective {b : ℕ} {v : Fin 3 → (Fin b → ZMod 2)}
    (hinj : Function.Injective v) :
    Function.Surjective (fun ac : (Fin b → ZMod 2) × ZMod 2 =>
      fun r : Fin 3 => z2Dot ac.1 (v r) + ac.2) := by
  intro t
  let u₁ : Fin b → ZMod 2 := fun i => v 1 i - v 0 i
  let u₂ : Fin b → ZMod 2 := fun i => v 2 i - v 0 i
  have hu₁_ne : u₁ ≠ 0 := by
    intro h
    have hv : v 1 = v 0 := funext fun i => sub_eq_zero.mp (congrFun h i)
    exact (by decide : (1 : Fin 3) ≠ 0) (hinj hv)
  have hu₂_ne : u₂ ≠ 0 := by
    intro h
    have hv : v 2 = v 0 := funext fun i => sub_eq_zero.mp (congrFun h i)
    exact (by decide : (2 : Fin 3) ≠ 0) (hinj hv)
  have hu₁₂_ne : u₁ ≠ u₂ := by
    intro h
    have hv : v 1 = v 2 := funext fun i => sub_left_inj.mp (congrFun h i)
    exact (by decide : (1 : Fin 3) ≠ 2) (hinj hv)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hu₁_ne
  have hu₁_i₁ : u₁ i₁ = 1 := by
    rcases zmod2_eq_zero_or_one (u₁ i₁) with h0 | h1
    · exact (hi₁ h0).elim
    · exact h1
  have hex_a : ∃ a : Fin b → ZMod 2, z2Dot a u₁ = t 1 - t 0 ∧ z2Dot a u₂ = t 2 - t 0 := by
    by_cases h21 : u₂ i₁ = 0
    · obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hu₂_ne
      have hu₂_i₂ : u₂ i₂ = 1 := by
        rcases zmod2_eq_zero_or_one (u₂ i₂) with h0 | h1
        · exact (hi₂ h0).elim
        · exact h1
      have hne12 : i₁ ≠ i₂ := fun h => by rw [h, hu₂_i₂] at h21; exact one_ne_zero h21
      refine ⟨fun i => if i = i₁ then (t 1 - t 0) - u₁ i₂ * (t 2 - t 0)
        else if i = i₂ then t 2 - t 0 else 0, ?_, ?_⟩
      · rw [z2Dot_two_support hne12, hu₁_i₁]; ring
      · rw [z2Dot_two_support hne12, h21, hu₂_i₂]; ring
    · have hu₂_i₁ : u₂ i₁ = 1 := by
        rcases zmod2_eq_zero_or_one (u₂ i₁) with h0 | h1
        · exact (h21 h0).elim
        · exact h1
      obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hu₁₂_ne
      have hne12 : i₁ ≠ i₂ := fun h => hi₂ (by rw [← h, hu₁_i₁, hu₂_i₁])
      rcases zmod2_eq_zero_or_one (u₁ i₂) with h12_0 | h12_1
      · have h22_1 : u₂ i₂ = 1 := by
          rcases zmod2_eq_zero_or_one (u₂ i₂) with h0 | h1
          · exact (hi₂ (h12_0.trans h0.symm)).elim
          · exact h1
        refine ⟨fun i => if i = i₁ then t 1 - t 0
          else if i = i₂ then (t 2 - t 0) - (t 1 - t 0) else 0, ?_, ?_⟩
        · rw [z2Dot_two_support hne12, hu₁_i₁, h12_0]; ring
        · rw [z2Dot_two_support hne12, hu₂_i₁, h22_1]; ring
      · have h22_0 : u₂ i₂ = 0 := by
          rcases zmod2_eq_zero_or_one (u₂ i₂) with h0 | h1
          · exact h0
          · exact (hi₂ (h12_1.trans h1.symm)).elim
        refine ⟨fun i => if i = i₁ then t 2 - t 0
          else if i = i₂ then (t 1 - t 0) - (t 2 - t 0) else 0, ?_, ?_⟩
        · rw [z2Dot_two_support hne12, hu₁_i₁, h12_1]; ring
        · rw [z2Dot_two_support hne12, hu₂_i₁, h22_0]; ring
  obtain ⟨a, ha1, ha2⟩ := hex_a
  refine ⟨(a, t 0 - z2Dot a (v 0)), funext fun r => ?_⟩
  have hsub : ∀ r' : Fin 3, z2Dot a (fun i => v r' i - v 0 i) = z2Dot a (v r') - z2Dot a (v 0) := by
    intro r'
    unfold z2Dot
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  have hsolve : ∀ r' : Fin 3, z2Dot a (fun i => v r' i - v 0 i) = t r' - t 0 →
      z2Dot a (v r') + (t 0 - z2Dot a (v 0)) = t r' := by
    intro r' hdiff
    have h := hsub r'
    rw [hdiff] at h
    calc
      z2Dot a (v r') + (t 0 - z2Dot a (v 0)) = (z2Dot a (v r') - z2Dot a (v 0)) + t 0 := by ring
      _ = (t r' - t 0) + t 0 := by rw [← h]
      _ = t r' := sub_add_cancel _ _
  fin_cases r
  · change z2Dot a (v 0) + (t 0 - z2Dot a (v 0)) = t 0
    rw [add_sub_cancel]
  · exact hsolve 1 ha1
  · exact hsolve 2 ha2

/-- **Exact `3`-Wise Independence of `affineBitHash b`** (uniform fiber equation). -/
theorem affineBitHash_threeWise (b : ℕ) {x : Fin 3 → (Fin b → Bool)} (hinj : Function.Injective x)
    (y : Fin 3 → Fin (2 ^ b)) :
    (Finset.univ.filter fun s : AffineSeed b =>
      ∀ r : Fin 3, affineBitHash b s (x r) = y r).card * (2 ^ b) ^ 3 =
      Fintype.card (AffineSeed b) := by
  let v : Fin 3 → (Fin b → ZMod 2) := fun r => vecOfBits (x r)
  have hvinj : Function.Injective v := vecOfBits_injective.comp hinj
  let φ : ((Fin b → Fin b → ZMod 2) × (Fin b → ZMod 2)) →+ (Fin 3 → Fin b → ZMod 2) :=
    { toFun := fun s r j => z2Dot (s.1 j) (v r) + s.2 j
      map_zero' := by
        ext r j
        simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, z2Dot, zero_mul,
          Finset.sum_const_zero, add_zero]
      map_add' := fun s₁ s₂ => by
        ext r j
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, z2Dot]
        have hsum : ∑ i : Fin b, (s₁.1 j i + s₂.1 j i) * v r i =
            ∑ i : Fin b, (s₁.1 j i * v r i + s₂.1 j i * v r i) :=
          Finset.sum_congr rfl fun i _ => add_mul _ _ _
        rw [hsum, Finset.sum_add_distrib]
        ring }
  have hsurj : Function.Surjective φ := by
    intro target
    have hrow : ∀ j : Fin b, ∃ ac : (Fin b → ZMod 2) × ZMod 2,
        ∀ r : Fin 3, z2Dot ac.1 (v r) + ac.2 = target r j := fun j => by
      obtain ⟨ac, hac⟩ := affineRowHom_surjective hvinj (fun r => target r j)
      exact ⟨ac, fun r => congrFun hac r⟩
    choose f hf using hrow
    exact ⟨(fun j => (f j).1, fun j => (f j).2), funext fun r => funext fun j => hf j r⟩
  let target : Fin 3 → Fin b → ZMod 2 := fun r => vecOfBits (toBits (y r))
  have hbij : (Finset.univ.filter fun s : AffineSeed b =>
      ∀ r : Fin 3, affineBitHash b s (x r) = y r).card =
      (Finset.univ.filter fun s : (Fin b → Fin b → ZMod 2) × (Fin b → ZMod 2) =>
        φ s = target).card := by
    refine Finset.card_bij
      (fun s _ => (fun j => vecOfBits (s.1 j), vecOfBits s.2)) ?_ ?_ ?_
    · intro s hs
      have hsr := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun r => funext fun j => ?_⟩
      change z2Dot (vecOfBits (s.1 j)) (vecOfBits (x r)) + b2z (s.2 j) =
        vecOfBits (toBits (y r)) j
      rw [← vecOfBits_toBits_affineBitHash, hsr r]
    · intro s₁ _ s₂ _ heq
      refine Prod.ext (funext fun j => vecOfBits_injective (congrFun (congrArg Prod.fst heq) j))
        (vecOfBits_injective (congrArg Prod.snd heq))
    · intro s hs
      have hφ := (Finset.mem_filter.mp hs).2
      refine ⟨(fun j => bitsOfVec (s.1 j), bitsOfVec s.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, ?_⟩
      · refine toBits_injective (vecOfBits_injective (funext fun j => ?_))
        rw [vecOfBits_toBits_affineBitHash]
        simp only [vecOfBits_bitsOfVec, bitsOfVec, b2z_z2b]
        exact congrFun (congrFun hφ r) j
      · exact Prod.ext (funext fun j => vecOfBits_bitsOfVec (s.1 j)) (vecOfBits_bitsOfVec s.2)
  have hcard := card_filter_addHom_surj φ hsurj target
  rw [hbij]
  have hdom : Fintype.card ((Fin b → Fin b → ZMod 2) × (Fin b → ZMod 2)) =
      Fintype.card (AffineSeed b) := by
    simp only [AffineSeed, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_bool,
      Fintype.card_fin]
  have hcod : Fintype.card (Fin 3 → Fin b → ZMod 2) = (2 ^ b) ^ 3 := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [hdom, hcod] at hcard
  exact hcard

private abbrev IsZ2Indep {b r : ℕ} (v : Fin r → (Fin b → ZMod 2)) : Prop :=
  ∀ c : Fin r → ZMod 2, (∑ i : Fin r, c i • v i) = 0 → c = 0

private def z2Span {b r : ℕ} (v : Fin r → (Fin b → ZMod 2)) : Finset (Fin b → ZMod 2) :=
  Finset.univ.image fun c : Fin r → ZMod 2 => ∑ i : Fin r, c i • v i

private lemma card_z2Span_of_indep {b r : ℕ} {v : Fin r → (Fin b → ZMod 2)}
    (hv : IsZ2Indep v) : (z2Span v).card = 2 ^ r := by
  unfold z2Span
  rw [Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · intro c₁ c₂ heq
    dsimp only at heq
    have hdiff : ∑ i : Fin r, (c₁ i - c₂ i) • v i = 0 := by
      have h1 : ∑ i : Fin r, (c₁ i - c₂ i) • v i =
          (∑ i : Fin r, c₁ i • v i) - (∑ i : Fin r, c₂ i • v i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
      rw [h1, heq, sub_self]
    have h0 := hv (fun i => c₁ i - c₂ i) hdiff
    exact funext fun i => sub_eq_zero.mp (congrFun h0 i)

private lemma isZ2Indep_snoc_iff {b r : ℕ} (v : Fin r → (Fin b → ZMod 2))
    (w : Fin b → ZMod 2) :
    IsZ2Indep (Fin.snoc v w) ↔ IsZ2Indep v ∧ w ∉ z2Span v := by
  constructor
  · intro h
    constructor
    · intro c hc
      have h0 := h (Fin.snoc c 0) (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
        exact hc)
      exact funext fun i => by
        have := congrFun h0 i.castSucc
        simpa only [Fin.snoc_castSucc, Pi.zero_apply] using this
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨c, _, hc⟩
      have h0 := h (Fin.snoc c 1) (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul]
        rw [hc]
        exact funext fun t => zmod2_add_self (w t))
      have hlast := congrFun h0 (Fin.last r)
      simp only [Fin.snoc_last, Pi.zero_apply] at hlast
      exact one_ne_zero hlast
  · rintro ⟨hv, hnot⟩ c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    rcases zmod2_eq_zero_or_one (c (Fin.last r)) with hlast0 | hlast1
    · rw [hlast0, zero_smul, add_zero] at hc
      have hinit := hv (fun i => c i.castSucc) hc
      exact funext fun i => Fin.lastCases hlast0 (fun j => congrFun hinit j) i
    · exfalso
      rw [hlast1, one_smul] at hc
      have hw_eq : w = ∑ i : Fin r, c i.castSucc • v i := by
        ext t
        have ht := congrFun hc t
        simp only [Pi.add_apply, Pi.zero_apply] at ht
        have hadd : (∑ i : Fin r, c i.castSucc • v i) t + w t + w t = 0 + w t :=
          congrArg (· + w t) ht
        rw [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
        exact hadd.symm
      exact hnot (Finset.mem_image.mpr ⟨fun i => c i.castSucc, Finset.mem_univ _, hw_eq.symm⟩)

private def snocExt {b d r : ℕ} (W₀ : Fin d → (Fin b → ZMod 2))
    (U : Fin r → (Fin b → ZMod 2)) : Fin (d + r) → (Fin b → ZMod 2) :=
  fun i => if h : i.val < d then W₀ ⟨i.val, h⟩ else U ⟨i.val - d, by omega⟩

private lemma snocExt_snoc {b d r : ℕ} (W₀ : Fin d → (Fin b → ZMod 2))
    (U : Fin r → (Fin b → ZMod 2)) (w : Fin b → ZMod 2) :
    snocExt W₀ (Fin.snoc U w) = Fin.snoc (snocExt W₀ U) w := by
  ext i t
  have hilt := i.isLt
  by_cases hi : i.val < d + r
  · have hi_eq : i = (⟨i.val, hi⟩ : Fin (d + r)).castSucc := rfl
    rw [hi_eq]
    simp only [Fin.snoc_castSucc, snocExt, Fin.val_castSucc]
    by_cases hjd : i.val < d
    · simp only [hjd, ↓reduceDIte]
    · simp only [hjd, ↓reduceDIte]
      have hcast : (⟨i.val - d, by omega⟩ : Fin (r + 1)) =
          (⟨i.val - d, by omega⟩ : Fin r).castSucc := rfl
      rw [hcast]
      simp only [Fin.snoc_castSucc]
  · have hi_eq : i = Fin.last (d + r) := by ext; simp only [Fin.val_last]; omega
    rw [hi_eq]
    have hnot : ¬ (d + r < d) := by omega
    simp only [snocExt, Fin.val_last, hnot, ↓reduceDIte]
    have hlast : (⟨d + r - d, by omega⟩ : Fin (r + 1)) = Fin.last r := by
      ext; simp only [Fin.val_last]; omega
    rw [hlast]
    have h1 := congrFun (Fin.snoc_last (α := fun _ => Fin b → ZMod 2) w U) t
    have h2 := congrFun (Fin.snoc_last (α := fun _ => Fin b → ZMod 2) w (snocExt W₀ U)) t
    exact h1.trans h2.symm

private lemma card_z2Indep_extensions {b d : ℕ} (W₀ : Fin d → (Fin b → ZMod 2))
    (hW₀ : IsZ2Indep W₀) : ∀ (r : ℕ), d + r ≤ b →
    (Finset.univ.filter fun U : Fin r → (Fin b → ZMod 2) =>
      IsZ2Indep (snocExt W₀ U)).card =
      ∏ i : Fin r, (2 ^ b - 2 ^ (d + i.val)) := by
  intro r
  induction r with
  | zero =>
    intro _
    have hflt : (Finset.univ.filter fun U : Fin 0 → (Fin b → ZMod 2) =>
        IsZ2Indep (snocExt W₀ U)) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro U _
      have heq : snocExt W₀ U = W₀ := by
        ext i t
        have hi : i.val < d := i.isLt
        simp only [snocExt, hi, ↓reduceDIte]
        rfl
      rw [heq]
      exact hW₀
    rw [hflt, Finset.card_univ, Finset.prod_eq_one (fun i _ => Fin.elim0 i)]
    simp only [Fintype.card_fun, Fintype.card_fin, pow_zero]
  | succ r ih =>
    intro hdr
    let Prev := Finset.univ.filter fun U : Fin r → (Fin b → ZMod 2) =>
      IsZ2Indep (snocExt W₀ U)
    let Cur := Finset.univ.filter fun U : Fin (r + 1) → (Fin b → ZMod 2) =>
      IsZ2Indep (snocExt W₀ U)
    let Sig := Prev.sigma fun U => Finset.univ.filter fun w : Fin b → ZMod 2 =>
      w ∉ z2Span (snocExt W₀ U)
    have hbij : Cur.card = Sig.card := by
      refine Finset.card_bij
        (fun U _ => ⟨fun j => U j.castSucc, U (Fin.last r)⟩) ?_ ?_ ?_
      · intro U hU
        have hind : IsZ2Indep (snocExt W₀ U) := (Finset.mem_filter.mp hU).2
        have hsnoc : U = Fin.snoc (fun j => U j.castSucc) (U (Fin.last r)) :=
          (Fin.snoc_init_self U).symm
        rw [hsnoc, snocExt_snoc, isZ2Indep_snoc_iff] at hind
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind.2⟩⟩
      · intro U₁ _ U₂ _ heq
        have h1 : (fun j : Fin r => U₁ j.castSucc) = (fun j : Fin r => U₂ j.castSucc) :=
          congrArg Sigma.fst heq
        have h2 : U₁ (Fin.last r) = U₂ (Fin.last r) := by
          have := congrArg Sigma.snd heq
          simpa only [heq_eq_eq] using this
        ext i t
        refine Fin.lastCases ?_ ?_ i
        · exact congrFun h2 t
        · intro j
          exact congrFun (congrFun h1 j) t
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        have hU : IsZ2Indep (snocExt W₀ p.1) := (Finset.mem_filter.mp hp1).2
        have hw : p.2 ∉ z2Span (snocExt W₀ p.1) := (Finset.mem_filter.mp hp2).2
        refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [snocExt_snoc, isZ2Indep_snoc_iff]
          exact ⟨hU, hw⟩
        · refine Sigma.ext (funext fun j => by simp only [Fin.snoc_castSucc]) ?_
          simp only [Fin.snoc_last, heq_eq_eq]
    have hSig : Sig.card = Prev.card * (2 ^ b - 2 ^ (d + r)) := by
      rw [Finset.card_sigma]
      have hterm : ∀ U ∈ Prev,
          (Finset.univ.filter fun w : Fin b → ZMod 2 => w ∉ z2Span (snocExt W₀ U)).card =
            2 ^ b - 2 ^ (d + r) := by
        intro U hU
        have hUind : IsZ2Indep (snocExt W₀ U) := (Finset.mem_filter.mp hU).2
        have hsdiff : (Finset.univ.filter fun w : Fin b → ZMod 2 =>
            w ∉ z2Span (snocExt W₀ U)) = Finset.univ \ z2Span (snocExt W₀ U) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        rw [hsdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, card_z2Span_of_indep hUind]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [hbij, hSig, ih (by omega), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

private lemma z2Dot_add_right {b : ℕ} (u x y : Fin b → ZMod 2) :
    z2Dot u (x + y) = z2Dot u x + z2Dot u y := by
  unfold z2Dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => mul_add _ _ _

private lemma z2Dot_smul_right {b : ℕ} (u : Fin b → ZMod 2) (c : ZMod 2) (x : Fin b → ZMod 2) :
    z2Dot u (c • x) = c * z2Dot u x := by
  unfold z2Dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma z2Dot_sum_right {b : ℕ} {ι : Type*} (s : Finset ι) (u : Fin b → ZMod 2)
    (f : ι → (Fin b → ZMod 2)) :
    z2Dot u (∑ i ∈ s, f i) = ∑ i ∈ s, z2Dot u (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, z2Dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, z2Dot_add_right, ih]

private lemma z2Dot_single {b : ℕ} (u : Fin b → ZMod 2) (t : Fin b) :
    z2Dot u (fun i => if i = t then 1 else 0) = u t := by
  unfold z2Dot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hrest : ∑ i ∈ Finset.univ.erase t, u i * (if i = t then (1 : ZMod 2) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, mul_zero]
  rw [hrest, add_zero]
  simp only [↓reduceIte, mul_one]

private lemma dotMap_surjective_of_isZ2Indep {b : ℕ} :
    ∀ {r : ℕ} (v : Fin r → (Fin b → ZMod 2)), IsZ2Indep v →
      Function.Surjective (fun x : Fin b → ZMod 2 => fun i : Fin r => z2Dot (v i) x) := by
  intro r
  induction r with
  | zero =>
    intro _ _ y
    exact ⟨0, funext fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro v hv
    let v' : Fin r → (Fin b → ZMod 2) := fun j => v j.castSucc
    let u : Fin b → ZMod 2 := v (Fin.last r)
    have hv' : IsZ2Indep v' := by
      have hsnoc : v = Fin.snoc v' u := (Fin.snoc_init_self v).symm
      rw [hsnoc, isZ2Indep_snoc_iff] at hv
      exact hv.1
    have hnotSpan : u ∉ z2Span v' := by
      have hsnoc : v = Fin.snoc v' u := (Fin.snoc_init_self v).symm
      rw [hsnoc, isZ2Indep_snoc_iff] at hv
      exact hv.2
    have hsurj' := ih v' hv'
    have hex_ker : ∃ x₀ : Fin b → ZMod 2, (∀ j : Fin r, z2Dot (v' j) x₀ = 0) ∧ z2Dot u x₀ = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ x : Fin b → ZMod 2, (∀ j : Fin r, z2Dot (v' j) x = 0) → z2Dot u x = 0 := by
        intro x hx
        rcases zmod2_eq_zero_or_one (z2Dot u x) with h0 | h1
        · exact h0
        · exact (hno x hx h1).elim
      have he_ex : ∀ j : Fin r, ∃ e : Fin b → ZMod 2,
          (fun k : Fin r => z2Dot (v' k) e) = fun k => if k = j then 1 else 0 :=
        fun j => hsurj' (fun k => if k = j then 1 else 0)
      choose e he using he_ex
      let c : Fin r → ZMod 2 := fun j => z2Dot u (e j)
      have hu_eq : ∑ j : Fin r, c j • v' j = u := by
        ext t
        let pt : Fin b → ZMod 2 := fun i => if i = t then 1 else 0
        let z : Fin b → ZMod 2 := pt + ∑ j : Fin r, (z2Dot (v' j) pt) • e j
        have hz_ker : ∀ k : Fin r, z2Dot (v' k) z = 0 := by
          intro k
          rw [z2Dot_add_right, z2Dot_sum_right]
          have hsum : ∑ j : Fin r, z2Dot (v' k) (z2Dot (v' j) pt • e j) = z2Dot (v' k) pt := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
            have hrest : ∑ j ∈ Finset.univ.erase k,
                z2Dot (v' k) (z2Dot (v' j) pt • e j) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              rw [z2Dot_smul_right]
              have hkj : z2Dot (v' k) (e j) = 0 := by
                have h := congrFun (he j) k
                simpa only [Finset.ne_of_mem_erase hj |>.symm, ↓reduceIte] using h
              rw [hkj, mul_zero]
            rw [hrest, add_zero, z2Dot_smul_right]
            have hkk : z2Dot (v' k) (e k) = 1 := by
              have h := congrFun (he k) k
              simpa only [↓reduceIte] using h
            rw [hkk, mul_one]
          rw [hsum, zmod2_add_self]
        have huz : z2Dot u z = 0 := hall0 z hz_ker
        rw [z2Dot_add_right, z2Dot_sum_right] at huz
        have hu_pt : z2Dot u pt = u t := z2Dot_single u t
        have hsum_t : ∑ j : Fin r, z2Dot u (z2Dot (v' j) pt • e j) =
            (∑ j : Fin r, c j • v' j) t := by
          rw [Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [z2Dot_smul_right, z2Dot_single]
          simp only [c, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hu_pt, hsum_t] at huz
        have hadd := congrArg (· + (∑ j : Fin r, c j • v' j) t) huz
        rw [add_assoc, zmod2_add_self, add_zero, zero_add] at hadd
        exact hadd.symm
      exact hnotSpan (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hu_eq⟩)
    obtain ⟨x₀, hx₀_ker, hx₀_u⟩ := hex_ker
    intro y
    obtain ⟨x₁, hx₁⟩ := hsurj' (fun j => y j.castSucc)
    let coeff : ZMod 2 := y (Fin.last r) + z2Dot u x₁
    refine ⟨x₁ + coeff • x₀, funext fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · change z2Dot u (x₁ + coeff • x₀) = y (Fin.last r)
      rw [z2Dot_add_right, z2Dot_smul_right, hx₀_u, mul_one]
      simp only [coeff]
      calc
        z2Dot u x₁ + (y (Fin.last r) + z2Dot u x₁) =
            y (Fin.last r) + (z2Dot u x₁ + z2Dot u x₁) := by ring
        _ = y (Fin.last r) := by rw [zmod2_add_self, add_zero]
    · intro j
      change z2Dot (v' j) (x₁ + coeff • x₀) = y j.castSucc
      rw [z2Dot_add_right, z2Dot_smul_right, hx₀_ker j, mul_zero, add_zero]
      exact congrFun hx₁ j

private lemma two_mul_prod_pow_sub_one_ge (a : ℕ) (ha : 2 ≤ a) :
    ∀ n : ℕ, a ≤ n + 1 →
      (2 ^ (n - 1) + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t ≤
        2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hle
    by_cases hbase : a = n + 2
    · subst hbase
      have hemp : Finset.Icc (n + 2) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty, Finset.prod_empty, Nat.mul_one, Nat.mul_one]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      simp only [Nat.add_sub_cancel]
      omega
    · have han : a ≤ n + 1 := by omega
      have hIcc : Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc a n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_insert hnotmem]
      have hih := ih han
      have hn1 : 1 ≤ n := by omega
      have hstep : (2 ^ n + 1) * 2 ^ n ≤ (2 ^ (n - 1) + 1) * (2 ^ (n + 1) - 1) := by
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by omega)
        have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
          have hne : n = (n - 1) + 1 := by omega
          conv_lhs => rw [hne, Nat.pow_succ]
          ring
        have h2n1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
          rw [Nat.pow_succ, h2n]; ring
        have hsub : 1 ≤ 2 ^ (n + 1) := by omega
        rw [h2n, h2n1]
        have hsub' : 1 ≤ 4 * 2 ^ (n - 1) := by omega
        zify [hsub']
        nlinarith
      have hprod_le :
          (2 ^ n + 1) * (2 ^ (n + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t) =
            2 * ((2 ^ n + 1) * 2 ^ n) * ∏ t ∈ Finset.Icc a n, 2 ^ t := by
        rw [Nat.pow_succ]; ring
      have hprod_rhs :
          2 ^ (n + 1) * ((2 ^ (n + 1) - 1) * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) =
            2 * (2 ^ (n + 1) - 1) * (2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) := by
        rw [Nat.pow_succ]; ring
      simp only [Nat.add_sub_cancel]
      rw [hprod_le, hprod_rhs]
      calc
        2 * ((2 ^ n + 1) * 2 ^ n) * ∏ t ∈ Finset.Icc a n, 2 ^ t
            ≤ 2 * ((2 ^ (n - 1) + 1) * (2 ^ (n + 1) - 1)) * ∏ t ∈ Finset.Icc a n, 2 ^ t := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hstep)
        _ = 2 * (2 ^ (n + 1) - 1) * ((2 ^ (n - 1) + 1) * ∏ t ∈ Finset.Icc a n, 2 ^ t) := by
          ring
        _ ≤ 2 * (2 ^ (n + 1) - 1) * (2 ^ n * ∏ t ∈ Finset.Icc a n, (2 ^ t - 1)) :=
          Nat.mul_le_mul_left _ hih

private lemma prod_indep_ge_half {b k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    (2 ^ b) ^ (b - k + 1) ≤ 2 * ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) := by
  have hfactor : ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) =
      (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
        ∏ i : Fin (b - k + 1), (2 ^ (b - 2 - i.val) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : 2 + i.val ≤ b := by omega
    have hexp : 2 ^ b = 2 ^ (2 + i.val) * 2 ^ (b - 2 - i.val) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hexp, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hreidx : ∀ f : ℕ → ℕ,
      ∏ i : Fin (b - k + 1), f (b - 2 - i.val) = ∏ t ∈ Finset.Icc (k - 2) (b - 2), f t := by
    intro f
    refine Finset.prod_bij (fun (i : Fin (b - k + 1)) _ => b - 2 - i.val) ?_ ?_ ?_ ?_
    · intro i _
      have := i.isLt
      simp only [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ heq
      have := i₁.isLt
      have := i₂.isLt
      ext
      omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨⟨b - 2 - t, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro _ _
      rfl
  have hhalf : ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t ≤
      2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1) := by
    have hmain := two_mul_prod_pow_sub_one_ge (k - 2) (by omega) (b - 2) (by omega)
    have h2 : 2 ^ (b - 2) ≤ 2 * (2 ^ (b - 2 - 1) + 1) := by
      have hbe : b - 2 = (b - 2 - 1) + 1 := by omega
      conv_lhs => rw [hbe, Nat.pow_succ]
      omega
    have hmul : 2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t ≤
        2 ^ (b - 2) * (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by
      calc
        2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t
            ≤ 2 * (2 ^ (b - 2 - 1) + 1) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t :=
          Nat.mul_le_mul_right _ h2
        _ = 2 * ((2 ^ (b - 2 - 1) + 1) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t) := by ring
        _ ≤ 2 * (2 ^ (b - 2) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) :=
          Nat.mul_le_mul_left 2 hmain
        _ = 2 ^ (b - 2) * (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  have hpow_prod : (2 ^ b) ^ (b - k + 1) =
      (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
        ∏ i : Fin (b - k + 1), 2 ^ (b - 2 - i.val) := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : ∏ i : Fin (b - k + 1), 2 ^ (2 + i.val) * 2 ^ (b - 2 - i.val) =
        ∏ _i : Fin (b - k + 1), 2 ^ b := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have := i.isLt
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow_prod, hfactor, hreidx (fun t => 2 ^ t), hreidx (fun t => 2 ^ t - 1)]
  calc
    (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) * ∏ t ∈ Finset.Icc (k - 2) (b - 2), 2 ^ t
        ≤ (∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
            (2 * ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) :=
      Nat.mul_le_mul_left _ hhalf
    _ = 2 * ((∏ i : Fin (b - k + 1), 2 ^ (2 + i.val)) *
          ∏ t ∈ Finset.Icc (k - 2) (b - 2), (2 ^ t - 1)) := by ring

private def e01 (b : ℕ) : Fin 2 → (Fin b → ZMod 2) :=
  fun i t => if i.val = 0 then (if t.val = 0 then 1 else 0) else (if t.val = 1 then 1 else 0)

private lemma isZ2Indep_e01 (b : ℕ) (hb : 4 ≤ b) : IsZ2Indep (e01 b) := by
  intro c hc
  have h0 : c 0 = 0 := by
    have ht := congrFun hc ⟨0, by omega⟩
    rw [Fin.sum_univ_two] at ht
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e01, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, mul_one, mul_zero, add_zero,
      Pi.zero_apply] using ht
  have h1 : c 1 = 0 := by
    have ht := congrFun hc ⟨1, by omega⟩
    rw [Fin.sum_univ_two] at ht
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e01, Fin.val_zero, Fin.val_one,
      ↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, mul_one, mul_zero, zero_add,
      Pi.zero_apply] using ht
  ext i
  fin_cases i
  · exact h0
  · exact h1

private def badRows (b k : ℕ) (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (A : Fin b → Fin b → Bool) : Fin (b - k + 1) → (Fin b → ZMod 2) :=
  fun t =>
    if h : t.val < b - k then vecOfBits (A ⟨k + t.val, by omega⟩)
    else vecOfBits (A ⟨k - 2, by omega⟩)

private def highRows (b k : ℕ) (hkb : k ≤ b)
    (A : Fin b → Fin b → Bool) : Fin (b - k) → (Fin b → ZMod 2) :=
  fun t => vecOfBits (A ⟨k + t.val, by omega⟩)

private abbrev InBadEvent (b : ℕ) (k : ℕ) (hk4 : 4 ≤ k) (hkb : k ≤ b)
    (s : AffineSeed b) : Prop :=
  IsZ2Indep (snocExt (e01 b) (badRows b k hk4 hkb s.1)) ∧
  vecOfBits (s.1 ⟨k - 1, by omega⟩) ∈ z2Span (highRows b k hkb s.1) ∧
  s.2 ⟨k - 2, by omega⟩ = true ∧
  s.2 ⟨k - 3, by omega⟩ = false ∧
  s.2 ⟨k - 4, by omega⟩ = false

private lemma inBadEvent_disjoint {b : ℕ} {k₁ k₂ : ℕ}
    (hk₁4 : 4 ≤ k₁) (hk₁b : k₁ ≤ b) (hk₂4 : 4 ≤ k₂) (hk₂b : k₂ ≤ b)
    (hlt : k₁ < k₂) (s : AffineSeed b) :
    ¬ (InBadEvent b k₁ hk₁4 hk₁b s ∧ InBadEvent b k₂ hk₂4 hk₂b s) := by
  rintro ⟨h1, h2⟩
  rcases Finset.mem_image.mp h2.2.1 with ⟨c, _, hc⟩
  let idx0 : Fin (2 + (b - k₁ + 1)) := ⟨2 + (k₂ - 1 - k₁), by omega⟩
  let d : Fin (2 + (b - k₁ + 1)) → ZMod 2 := fun i =>
    if i = idx0 then 1
    else if h : 2 + (k₂ - k₁) ≤ i.val ∧ i.val < 2 + (b - k₁) then
      c ⟨i.val - (2 + (k₂ - k₁)), by omega⟩
    else 0
  have hsum : ∑ i : Fin (2 + (b - k₁ + 1)),
      d i • snocExt (e01 b) (badRows b k₁ hk₁4 hk₁b s.1) i = 0 := by
    let T := Finset.univ.filter fun i : Fin (2 + (b - k₁ + 1)) =>
      2 + (k₂ - k₁) ≤ i.val ∧ i.val < 2 + (b - k₁)
    have hidx0_notT : idx0 ∉ T := by
      simp only [T, idx0, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsupp : ∑ i : Fin (2 + (b - k₁ + 1)),
        d i • snocExt (e01 b) (badRows b k₁ hk₁4 hk₁b s.1) i =
        ∑ i ∈ insert idx0 T,
          d i • snocExt (e01 b) (badRows b k₁ hk₁4 hk₁b s.1) i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      have hne0 : i ≠ idx0 := fun h => hi (h ▸ Finset.mem_insert_self _ _)
      have hnotT : ¬ (2 + (k₂ - k₁) ≤ i.val ∧ i.val < 2 + (b - k₁)) := fun h =>
        hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      simp only [d, hne0, hnotT, ↓reduceIte, ↓reduceDIte, zero_smul]
    rw [hsupp, Finset.sum_insert hidx0_notT]
    have hval0 : d idx0 • snocExt (e01 b) (badRows b k₁ hk₁4 hk₁b s.1) idx0 =
        vecOfBits (s.1 ⟨k₂ - 1, by omega⟩) := by
      have hge2 : ¬ (idx0.val < 2) := by simp only [idx0]; omega
      have hltbk : idx0.val - 2 < b - k₁ := by simp only [idx0]; omega
      simp only [d, ↓reduceIte, one_smul, snocExt, hge2, ↓reduceDIte, badRows, hltbk]
      have hidx_eq : (⟨k₁ + (idx0.val - 2), by omega⟩ : Fin b) = ⟨k₂ - 1, by omega⟩ := by
        ext; simp only [idx0]; omega
      rw [hidx_eq]
    have hsumT : ∑ i ∈ T, d i • snocExt (e01 b) (badRows b k₁ hk₁4 hk₁b s.1) i =
        ∑ t : Fin (b - k₂), c t • highRows b k₂ hk₂b s.1 t := by
      refine Finset.sum_bij (fun i hi => ⟨i.val - (2 + (k₂ - k₁)), by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1' := (Finset.mem_filter.mp hi₁).2
        have h2' := (Finset.mem_filter.mp hi₂).2
        ext
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      · intro t _
        have htlt := t.isLt
        refine ⟨⟨2 + (k₂ - k₁) + t.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
        ext
        dsimp only
        omega
      · intro i hi
        have hTi := (Finset.mem_filter.mp hi).2
        have hne0 : i ≠ idx0 := fun h => hidx0_notT (h ▸ hi)
        have hge2 : ¬ (i.val < 2) := by omega
        have hltbk : i.val - 2 < b - k₁ := by omega
        simp only [d, hne0, ↓reduceIte, hTi, and_self, ↓reduceDIte, snocExt, hge2, badRows, hltbk,
          highRows]
        have hidx_eq : (⟨k₁ + (i.val - 2), by omega⟩ : Fin b) =
            ⟨k₂ + (i.val - (2 + (k₂ - k₁))), by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx_eq]
    rw [hval0, hsumT, hc]
    exact funext fun t => zmod2_add_self _
  have hd0 := h1.1 d hsum
  have h10 := congrFun hd0 idx0
  simp only [d, ↓reduceIte, Pi.zero_apply] at h10
  exact one_ne_zero h10

private lemma card_badEvent_ge {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b) :
    Fintype.card (AffineSeed b) ≤
      2 ^ (k + 4) * (Finset.univ.filter fun s : AffineSeed b =>
        InBadEvent b k hk4 hkb s).card := by
  let M := Finset.univ.filter fun A : Fin b → Fin b → Bool =>
    IsZ2Indep (snocExt (e01 b) (badRows b k hk4 hkb A)) ∧
    vecOfBits (A ⟨k - 1, by omega⟩) ∈ z2Span (highRows b k hkb A)
  let C := Finset.univ.filter fun c : Fin b → Bool =>
    c ⟨k - 2, by omega⟩ = true ∧ c ⟨k - 3, by omega⟩ = false ∧ c ⟨k - 4, by omega⟩ = false
  have hprod : (Finset.univ.filter fun s : AffineSeed b => InBadEvent b k hk4 hkb s) =
      M ×ˢ C := by
    ext ⟨A, c⟩
    simp only [M, C, InBadEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_assoc]
  have hCcard : C.card * 8 = 2 ^ b := by
    let S3 : Finset (Fin b) := {⟨k - 2, by omega⟩, ⟨k - 3, by omega⟩, ⟨k - 4, by omega⟩}
    let vals : Fin b → Bool := fun i => decide (i.val = k - 2)
    have hCeq : C = Finset.univ.filter fun c : Fin b → Bool => ∀ i ∈ S3, c i = vals i := by
      ext c
      simp only [C, S3, vals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h2, h3, h4⟩ i (rfl | rfl | rfl)
        · simpa only [decide_true] using h2
        · have hne : k - 3 ≠ k - 2 := by omega
          simpa only [hne, decide_false] using h3
        · have hne : k - 4 ≠ k - 2 := by omega
          simpa only [hne, decide_false] using h4
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · simpa only [decide_true] using h ⟨k - 2, by omega⟩ (Or.inl rfl)
        · have hne : k - 3 ≠ k - 2 := by omega
          simpa only [hne, decide_false] using h ⟨k - 3, by omega⟩ (Or.inr (Or.inl rfl))
        · have hne : k - 4 ≠ k - 2 := by omega
          simpa only [hne, decide_false] using h ⟨k - 4, by omega⟩ (Or.inr (Or.inr rfl))
    have hS3card : S3.card = 3 := by
      have hne1 : (⟨k - 2, by omega⟩ : Fin b) ≠ ⟨k - 3, by omega⟩ := fun h => by
        have hv : k - 2 = k - 3 := congrArg Fin.val h; omega
      have hne2 : (⟨k - 2, by omega⟩ : Fin b) ≠ ⟨k - 4, by omega⟩ := fun h => by
        have hv : k - 2 = k - 4 := congrArg Fin.val h; omega
      have hne3 : (⟨k - 3, by omega⟩ : Fin b) ≠ ⟨k - 4, by omega⟩ := fun h => by
        have hv : k - 3 = k - 4 := congrArg Fin.val h; omega
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
      simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, or_self, not_false_eq_true]
    rw [hCeq]
    have h := card_filter_boolFun_eq S3 vals
    rw [hS3card] at h
    exact h
  let GoodU := Finset.univ.filter fun U : Fin (b - k + 1) → (Fin b → ZMod 2) =>
    IsZ2Indep (snocExt (e01 b) U)
  let Sig := GoodU.sigma fun U =>
    z2Span (fun t : Fin (b - k) => U t.castSucc) ×ˢ
      (Finset.univ : Finset (Fin (k - 2) → (Fin b → ZMod 2)))
  have hMbij : M.card = Sig.card := by
    refine Finset.card_bij
      (fun A _ => ⟨badRows b k hk4 hkb A,
        (vecOfBits (A ⟨k - 1, by omega⟩),
          fun t : Fin (k - 2) => vecOfBits (A ⟨t.val, by omega⟩))⟩) ?_ ?_ ?_
    · intro A hA
      rcases (Finset.mem_filter.mp hA).2 with ⟨hind, hspan⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩,
        Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
      have hhigh : (fun t : Fin (b - k) => badRows b k hk4 hkb A t.castSucc) =
          highRows b k hkb A := by
        ext t j
        simp only [badRows, highRows, Fin.val_castSucc, t.isLt, ↓reduceDIte]
      rw [hhigh]
      exact hspan
    · intro A₁ _ A₂ _ heq
      have hU : badRows b k hk4 hkb A₁ = badRows b k hk4 hkb A₂ := congrArg Sigma.fst heq
      have hpair : (vecOfBits (A₁ ⟨k - 1, by omega⟩),
            fun t : Fin (k - 2) => vecOfBits (A₁ ⟨t.val, by omega⟩)) =
          (vecOfBits (A₂ ⟨k - 1, by omega⟩),
            fun t : Fin (k - 2) => vecOfBits (A₂ ⟨t.val, by omega⟩)) := by
        have := congrArg Sigma.snd heq
        simpa only [heq_eq_eq] using this
      ext j
      by_cases hj1 : j.val < k - 2
      · have h := congrFun (congrArg Prod.snd hpair) ⟨j.val, hj1⟩
        exact congrFun (vecOfBits_injective h) _
      · by_cases hj2 : j.val = k - 2
        · have h := congrFun hU (Fin.last (b - k))
          have hnot : ¬ (b - k < b - k) := Nat.lt_irrefl _
          simp only [badRows, Fin.val_last, hnot, ↓reduceDIte] at h
          have hj_eq : j = ⟨k - 2, by omega⟩ := by ext; exact hj2
          rw [hj_eq]
          exact congrFun (vecOfBits_injective h) _
        · by_cases hj3 : j.val = k - 1
          · have h := congrArg Prod.fst hpair
            have hj_eq : j = ⟨k - 1, by omega⟩ := by ext; exact hj3
            rw [hj_eq]
            exact congrFun (vecOfBits_injective h) _
          · have h := congrFun hU ⟨j.val - k, by omega⟩
            have hlt : j.val - k < b - k := by omega
            simp only [badRows, hlt, ↓reduceDIte] at h
            have hj_eq : (⟨k + (j.val - k), by omega⟩ : Fin b) = j := by ext; dsimp only; omega
            rw [hj_eq] at h
            exact congrFun (vecOfBits_injective h) _
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hpU, hpRest⟩
      rcases Finset.mem_product.mp hpRest with ⟨hpw, _⟩
      let U := p.1
      let w := p.2.1
      let rest := p.2.2
      let A : Fin b → Fin b → Bool := fun j =>
        if h1 : j.val < k - 2 then bitsOfVec (rest ⟨j.val, h1⟩)
        else if h2 : j.val = k - 2 then bitsOfVec (U (Fin.last (b - k)))
        else if h3 : j.val = k - 1 then bitsOfVec w
        else bitsOfVec (U ⟨j.val - k, by omega⟩)
      have hbadA : badRows b k hk4 hkb A = U := by
        ext t i
        have htlt := t.isLt
        by_cases ht : t.val < b - k
        · have h1 : ¬ (k + t.val < k - 2) := by omega
          have h2 : ¬ (k + t.val = k - 2) := by omega
          have h3 : ¬ (k + t.val = k - 1) := by omega
          simp only [badRows, ht, ↓reduceDIte, A, h1, h2, h3, vecOfBits_bitsOfVec]
          have hteq : (⟨k + t.val - k, by omega⟩ : Fin (b - k + 1)) = t := by
            ext; dsimp only; omega
          rw [hteq]
        · have h1 : ¬ (k - 2 < k - 2) := Nat.lt_irrefl _
          have ht_eq : t = Fin.last (b - k) := by ext; simp only [Fin.val_last]; omega
          rw [ht_eq]
          have hnot : ¬ ((Fin.last (b - k)).val < b - k) := by simp only [Fin.val_last]; omega
          simp only [badRows, hnot, ↓reduceDIte, A, h1, vecOfBits_bitsOfVec]
      have hwA : vecOfBits (A ⟨k - 1, by omega⟩) = w := by
        have h1 : ¬ (k - 1 < k - 2) := by omega
        have h2 : ¬ (k - 1 = k - 2) := by omega
        simp only [A, h1, h2, ↓reduceDIte, vecOfBits_bitsOfVec]
      have hrestA : (fun t : Fin (k - 2) => vecOfBits (A ⟨t.val, by omega⟩)) = rest := by
        ext t i
        simp only [A, t.isLt, ↓reduceDIte, vecOfBits_bitsOfVec]
      have hhighA : highRows b k hkb A = fun t : Fin (b - k) => U t.castSucc := by
        ext t i
        have h := congrFun (congrFun hbadA t.castSucc) i
        simpa only [badRows, highRows, Fin.val_castSucc, t.isLt, ↓reduceDIte] using h
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [hbadA]
        exact (Finset.mem_filter.mp hpU).2
      · rw [hwA, hhighA]
        exact hpw
      · refine Sigma.ext hbadA ?_
        simp only [hwA, hrestA, heq_eq_eq]
        rfl
  have hSigCard : Sig.card = GoodU.card * (2 ^ (b - k) * (2 ^ b) ^ (k - 2)) := by
    rw [Finset.card_sigma]
    have hterm : ∀ U ∈ GoodU,
        (z2Span (fun t : Fin (b - k) => U t.castSucc) ×ˢ
          (Finset.univ : Finset (Fin (k - 2) → (Fin b → ZMod 2)))).card =
          2 ^ (b - k) * (2 ^ b) ^ (k - 2) := by
      intro U hU
      have hUind : IsZ2Indep (snocExt (e01 b) U) := (Finset.mem_filter.mp hU).2
      have hhighInd : IsZ2Indep (fun t : Fin (b - k) => U t.castSucc) := by
        intro c hc
        let d : Fin (2 + (b - k + 1)) → ZMod 2 := fun i =>
          if h : 2 ≤ i.val ∧ i.val < 2 + (b - k) then c ⟨i.val - 2, by omega⟩ else 0
        have hsum0 : ∑ i : Fin (2 + (b - k + 1)), d i • snocExt (e01 b) U i = 0 := by
          let T := Finset.univ.filter fun i : Fin (2 + (b - k + 1)) =>
            2 ≤ i.val ∧ i.val < 2 + (b - k)
          have hsupp : ∑ i : Fin (2 + (b - k + 1)), d i • snocExt (e01 b) U i =
              ∑ i ∈ T, d i • snocExt (e01 b) U i :=
            (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
              have hnot : ¬ (2 ≤ i.val ∧ i.val < 2 + (b - k)) := fun h =>
                hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              simp only [d, hnot, ↓reduceDIte, zero_smul]).symm
          rw [hsupp]
          have hbijT : ∑ i ∈ T, d i • snocExt (e01 b) U i =
              ∑ t : Fin (b - k), c t • U t.castSucc := by
            refine Finset.sum_bij (fun i hi => ⟨i.val - 2, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ hi₁ i₂ hi₂ heq
              have h1 := (Finset.mem_filter.mp hi₁).2
              have h2 := (Finset.mem_filter.mp hi₂).2
              ext
              have := congrArg Fin.val heq
              dsimp only at this
              omega
            · intro t _
              have htlt := t.isLt
              refine ⟨⟨2 + t.val, by omega⟩,
                Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
              ext; dsimp only; omega
            · intro i hi
              have hTi := (Finset.mem_filter.mp hi).2
              have hge2 : ¬ (i.val < 2) := by omega
              simp only [d, hTi, and_self, ↓reduceDIte, snocExt, hge2]
              rfl
          rw [hbijT]
          exact hc
        have hd0 := hUind d hsum0
        ext t
        have htlt := t.isLt
        have ht := congrFun hd0 ⟨2 + t.val, by omega⟩
        have hcond : 2 ≤ (2 + t.val) ∧ 2 + t.val < 2 + (b - k) := by omega
        simp only [d, hcond, and_self, ↓reduceDIte, Pi.zero_apply] at ht
        have hteq : (⟨2 + t.val - 2, by omega⟩ : Fin (b - k)) = t := by
          ext; dsimp only; omega
        rw [hteq] at ht
        exact ht
      rw [Finset.card_product, card_z2Span_of_indep hhighInd]
      simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hGoodU : (2 ^ b) ^ (b - k + 1) ≤ 2 * GoodU.card := by
    have hcardU := card_z2Indep_extensions (e01 b) (isZ2Indep_e01 b hb) (b - k + 1) (by omega)
    change GoodU.card = ∏ i : Fin (b - k + 1), (2 ^ b - 2 ^ (2 + i.val)) at hcardU
    rw [hcardU]
    exact prod_indep_ge_half hk4 hkb
  have hMge : (2 ^ b) ^ b ≤ 2 ^ (k + 1) * M.card := by
    rw [hMbij, hSigCard]
    have h2kb : 2 ^ k * 2 ^ (b - k) = 2 ^ b := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hkb]
    have hpowb : (2 ^ b) ^ b = (2 ^ b) ^ (b - k + 1) * (2 ^ b * (2 ^ b) ^ (k - 2)) := by
      have h1 : 2 ^ b * (2 ^ b) ^ (k - 2) = (2 ^ b) ^ (1 + (k - 2)) := by
        rw [Nat.pow_add, pow_one]
      rw [h1, ← Nat.pow_add]
      congr 1
      omega
    calc
      (2 ^ b) ^ b = (2 ^ b) ^ (b - k + 1) * (2 ^ b * (2 ^ b) ^ (k - 2)) := hpowb
      _ ≤ (2 * GoodU.card) * (2 ^ b * (2 ^ b) ^ (k - 2)) := Nat.mul_le_mul_right _ hGoodU
      _ = (2 * GoodU.card) * ((2 ^ k * 2 ^ (b - k)) * (2 ^ b) ^ (k - 2)) := by rw [h2kb]
      _ = 2 ^ (k + 1) * (GoodU.card * (2 ^ (b - k) * (2 ^ b) ^ (k - 2))) := by
        rw [Nat.pow_succ]; ring
  have hseed : Fintype.card (AffineSeed b) = (2 ^ b) ^ b * 2 ^ b := by
    simp only [AffineSeed, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hprod, Finset.card_product, hseed]
  calc
    (2 ^ b) ^ b * 2 ^ b = (2 ^ b) ^ b * (C.card * 8) := by rw [hCcard]
    _ ≤ (2 ^ (k + 1) * M.card) * (C.card * 8) := Nat.mul_le_mul_right _ hMge
    _ = 2 ^ (k + 4) * (M.card * C.card) := by
      have hpow4 : 2 ^ (k + 4) = 2 ^ (k + 1) * 8 := by
        have : k + 4 = (k + 1) + 3 := by omega
        rw [this, Nat.pow_add]
      rw [hpow4]; ring

private lemma sum_low_bits_lt {b : ℕ} (f : Fin b → Bool) {t : ℕ} (ht : t ≤ b) :
    (∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < t,
      if f j then 2 ^ j.val else 0) < 2 ^ t := by
  let g : Fin t → Bool := fun i => f ⟨i.val, by omega⟩
  have heq : (∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < t,
      if f j then 2 ^ j.val else 0) =
      (ofBits g).val := by
    unfold ofBits
    dsimp only
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)
    · intro i _
      exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    · intro j _; rfl
  rw [heq]
  exact (ofBits g).isLt

private lemma z2Dot_single_left {b : ℕ} (t : Fin b) (v : Fin b → ZMod 2) :
    z2Dot (fun i => if i = t then 1 else 0) v = v t := by
  unfold z2Dot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
  have hrest : ∑ i ∈ Finset.univ.erase t, (if i = t then (1 : ZMod 2) else 0) * v i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, zero_mul]
  rw [hrest, add_zero]
  simp only [↓reduceIte, one_mul]

private lemma probes_ge_on_badEvent {b : ℕ} (hb : 4 ≤ b) {k : ℕ} (hk4 : 4 ≤ k) (hkb : k ≤ b)
    {s : AffineSeed b} (hs : InBadEvent b k hk4 hkb s) :
    2 ^ (k - 4) + 1 ≤
      linearProbingProbes (2 ^ b) (affineBitHash b s)
        (threeQuarterKeyList b (by omega)) (zeroKey b) := by
  classical
  have h2b_pos : 0 < 2 ^ b := Nat.pow_pos (by omega)
  let L : ℕ := ∑ j ∈ Finset.univ.filter fun j : Fin b => k - 1 ≤ j.val,
    if s.2 j then 2 ^ j.val else 0
  have hL_bound : L + 2 ^ (k - 1) ≤ 2 ^ b := by
    let fmax : Fin b → Bool := fun j => if k - 1 ≤ j.val then s.2 j else true
    have hsplit : (ofBits fmax).val =
        L + ∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < k - 1, 2 ^ j.val := by
      unfold ofBits
      dsimp only
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b => k - 1 ≤ j.val)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [fmax, (Finset.mem_filter.mp hj).2, ↓reduceIte]
      · have hnot : (Finset.univ.filter fun j : Fin b => ¬ (k - 1 ≤ j.val)) =
            (Finset.univ.filter fun j : Fin b => j.val < k - 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hnot]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : ¬ (k - 1 ≤ j.val) := by have := (Finset.mem_filter.mp hj).2; omega
        simp only [fmax, hlt, ↓reduceIte]
    have hgeom : (∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < k - 1, 2 ^ j.val) + 1 =
        2 ^ (k - 1) := by
      have hbi : (∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < k - 1, 2 ^ j.val) =
          ∑ t ∈ Finset.range (k - 1), 2 ^ t := by
        refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro t ht
          exact ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩
        · intro _ _; rfl
      rw [hbi]
      have hsum_pow : ∀ n : ℕ, (∑ t ∈ Finset.range n, 2 ^ t) + 1 = 2 ^ n := by
        intro n
        induction n with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, pow_zero]
        | succ n ih =>
          rw [Finset.sum_range_succ, Nat.pow_succ]
          omega
      exact hsum_pow (k - 1)
    have hlt := (ofBits fmax).isLt
    omega
  let start : Fin (2 ^ b) := ⟨L, by have : 0 < 2 ^ (k - 1) := Nat.pow_pos (by omega); omega⟩
  let rows := snocExt (e01 b) (badRows b k hk4 hkb s.1)
  let φ : (Fin b → ZMod 2) →+ (Fin (2 + (b - k + 1)) → ZMod 2) :=
    { toFun := fun v i => z2Dot (rows i) v
      map_zero' := by
        ext i
        simp only [z2Dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      map_add' := fun v₁ v₂ => by
        ext i
        exact z2Dot_add_right (rows i) v₁ v₂ }
  have hsurj : Function.Surjective φ := dotMap_surjective_of_isZ2Indep rows hs.1
  have hfib_card : ∀ target : Fin (2 + (b - k + 1)) → ZMod 2,
      (Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = target).card = 2 ^ (k - 3) := by
    intro target
    have h := card_filter_addHom_surj φ hsurj target
    have hdom : Fintype.card (Fin b → ZMod 2) = 2 ^ b := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcod : Fintype.card (Fin (2 + (b - k + 1)) → ZMod 2) = 2 ^ (b - k + 3) := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      congr 1; omega
    rw [hdom, hcod] at h
    have hmul : 2 ^ (k - 3) * 2 ^ (b - k + 3) = 2 ^ b := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [← hmul] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) h
  let mkTarget : ZMod 2 → ZMod 2 → (Fin (2 + (b - k + 1)) → ZMod 2) := fun t0 t1 i =>
    if i.val = 0 then t0
    else if i.val = 1 then t1
    else if i.val = 2 + (b - k) then 1
    else 0
  let F1 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = mkTarget 1 0
  let F2 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = mkTarget 0 1
  let F3 := Finset.univ.filter fun v : Fin b → ZMod 2 => φ v = mkTarget 1 1
  have hdisj12 : Disjoint F1 F2 := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    have h := congrFun ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
      ⟨0, by omega⟩
    simp only [mkTarget, ↓reduceIte] at h
    exact one_ne_zero h
  have hdisj13 : Disjoint F1 F3 := by
    refine Finset.disjoint_left.mpr fun v hv1 hv3 => ?_
    have h := congrFun ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv3).2)
      ⟨1, by omega⟩
    simp only [mkTarget, Nat.one_ne_zero, ↓reduceIte] at h
    exact one_ne_zero h.symm
  have hdisj23 : Disjoint F2 F3 := by
    refine Finset.disjoint_left.mpr fun v hv2 hv3 => ?_
    have h := congrFun ((Finset.mem_filter.mp hv2).2.symm.trans (Finset.mem_filter.mp hv3).2)
      ⟨0, by omega⟩
    simp only [mkTarget, ↓reduceIte] at h
    exact one_ne_zero h.symm
  let GoodV := F1 ∪ F2 ∪ F3
  have hGoodV_card : GoodV.card = 3 * 2 ^ (k - 3) := by
    have hdisj12_3 : Disjoint (F1 ∪ F2) F3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
      hfib_card, hfib_card, hfib_card]
    ring
  let I := (Finset.range (2 ^ (k - 2))).image (cyclicSlot (2 ^ b) start)
  let keys := threeQuarterKeyList b (by omega)
  have hgood_props : ∀ v ∈ GoodV,
      bitsOfVec v ∈ keys ∧ affineBitHash b s (bitsOfVec v) ∈ I := by
    intro v hv
    have hcase : φ v = mkTarget 1 0 ∨ φ v = mkTarget 0 1 ∨ φ v = mkTarget 1 1 := by
      rcases Finset.mem_union.mp hv with hv12 | hv3
      · rcases Finset.mem_union.mp hv12 with hv1 | hv2
        · exact Or.inl (Finset.mem_filter.mp hv1).2
        · exact Or.inr (Or.inl (Finset.mem_filter.mp hv2).2)
      · exact Or.inr (Or.inr (Finset.mem_filter.mp hv3).2)
    have hdot_e : ∀ (idx : ℕ) (hidx : idx < 2),
        z2Dot (rows ⟨idx, by omega⟩) v = v ⟨idx, by omega⟩ := by
      intro idx hidx
      have hvec : rows ⟨idx, by omega⟩ =
          fun t => if t = ⟨idx, by omega⟩ then 1 else 0 := by
        ext t
        have hcase_idx : idx = 0 ∨ idx = 1 := by omega
        rcases hcase_idx with rfl | rfl
        · simp only [rows, snocExt, hidx, ↓reduceDIte, e01, ↓reduceIte, Fin.ext_iff]
        · simp only [rows, snocExt, hidx, ↓reduceDIte, e01, Nat.one_ne_zero, ↓reduceIte,
            Fin.ext_iff]
      rw [hvec, z2Dot_single_left]
    have hmem_keys : bitsOfVec v ∈ keys := by
      have hor : (bitsOfVec v ⟨0, by omega⟩ || bitsOfVec v ⟨1, by omega⟩) = true := by
        rcases hcase with h10 | h01 | h11
        · have hv0 : v ⟨0, by omega⟩ = 1 := by
            rw [← hdot_e 0 (by decide)]; exact congrFun h10 ⟨0, by omega⟩
          simp only [bitsOfVec, hv0, z2b, decide_true, Bool.true_or]
        · have hv1 : v ⟨1, by omega⟩ = 1 := by
            rw [← hdot_e 1 (by decide)]; exact congrFun h01 ⟨1, by omega⟩
          simp only [bitsOfVec, hv1, z2b, decide_true, Bool.or_true]
        · have hv0 : v ⟨0, by omega⟩ = 1 := by
            rw [← hdot_e 0 (by decide)]; exact congrFun h11 ⟨0, by omega⟩
          simp only [bitsOfVec, hv0, z2b, decide_true, Bool.true_or]
      unfold keys threeQuarterKeyList
      rw [List.mem_filterMap]
      refine ⟨ofBits (bitsOfVec v), List.mem_finRange _, ?_⟩
      change (if (toBits (ofBits (bitsOfVec v)) ⟨0, by omega⟩ ||
          toBits (ofBits (bitsOfVec v)) ⟨1, by omega⟩) = true
        then some (toBits (ofBits (bitsOfVec v))) else none) = some (bitsOfVec v)
      simp only [toBits_ofBits, hor, ↓reduceIte]
    have hmkTarget : ∀ (idx : Fin (2 + (b - k + 1))) (t0 t1 : ZMod 2), 2 ≤ idx.val →
        mkTarget t0 t1 idx = if idx.val = 2 + (b - k) then 1 else 0 := by
      intro idx t0 t1 hge2
      have h0 : idx.val ≠ 0 := by omega
      have h1 : idx.val ≠ 1 := by omega
      simp only [mkTarget, h0, h1, ↓reduceIte]
    have hdot_of_idx : ∀ (idx : Fin (2 + (b - k + 1))) (val : ZMod 2),
        (∀ t0 t1 : ZMod 2, mkTarget t0 t1 idx = val) → z2Dot (rows idx) v = val := by
      intro idx val htgt
      rcases hcase with h | h | h
      · exact (congrFun h idx).trans (htgt 1 0)
      · exact (congrFun h idx).trans (htgt 0 1)
      · exact (congrFun h idx).trans (htgt 1 1)
    have hdot_high : ∀ j : Fin b, k ≤ j.val → z2Dot (vecOfBits (s.1 j)) v = 0 := by
      intro j hj
      have hjlt := j.isLt
      let idx : Fin (2 + (b - k + 1)) := ⟨2 + (j.val - k), by omega⟩
      have hrow_eq : rows idx = vecOfBits (s.1 j) := by
        have hge2 : ¬ (idx.val < 2) := by simp only [idx]; omega
        have hltbk : idx.val - 2 < b - k := by simp only [idx]; omega
        simp only [rows, snocExt, hge2, ↓reduceDIte, badRows, hltbk]
        have hjeq : (⟨k + (idx.val - 2), by omega⟩ : Fin b) = j := by
          ext; simp only [idx]; omega
        rw [hjeq]
      rw [← hrow_eq]
      exact hdot_of_idx idx 0 fun t0 t1 => by
        rw [hmkTarget idx t0 t1 (by simp only [idx]; omega)]
        have hlast : idx.val ≠ 2 + (b - k) := by simp only [idx]; omega
        simp only [hlast, ↓reduceIte]
    have hdot_km1 : z2Dot (vecOfBits (s.1 ⟨k - 1, by omega⟩)) v = 0 := by
      rcases Finset.mem_image.mp hs.2.1 with ⟨c, _, hc⟩
      rw [← hc]
      unfold z2Dot
      have hswap : ∑ t : Fin b, (∑ i : Fin (b - k), c i • highRows b k hkb s.1 i) t * v t =
          ∑ i : Fin (b - k), c i * z2Dot (highRows b k hkb s.1 i) v := by
        have h1 : ∀ t : Fin b, (∑ i : Fin (b - k), c i • highRows b k hkb s.1 i) t * v t =
            ∑ i : Fin (b - k), c i * (highRows b k hkb s.1 i t * v t) := by
          intro t
          rw [Finset.sum_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        rfl
      rw [hswap]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hilt := i.isLt
      have h0 := hdot_high ⟨k + i.val, by omega⟩ (by dsimp only; omega)
      change c i * z2Dot (vecOfBits (s.1 ⟨k + i.val, by omega⟩)) v = 0
      rw [h0, mul_zero]
    have hdot_km2 : z2Dot (vecOfBits (s.1 ⟨k - 2, by omega⟩)) v = 1 := by
      let idx : Fin (2 + (b - k + 1)) := ⟨2 + (b - k), by omega⟩
      have hrow_eq : rows idx = vecOfBits (s.1 ⟨k - 2, by omega⟩) := by
        have hge2 : ¬ (idx.val < 2) := by simp only [idx]; omega
        have hnot : ¬ (idx.val - 2 < b - k) := by simp only [idx]; omega
        simp only [rows, snocExt, hge2, ↓reduceDIte, badRows, hnot]
      rw [← hrow_eq]
      exact hdot_of_idx idx 1 fun t0 t1 => by
        rw [hmkTarget idx t0 t1 (by simp only [idx]; omega)]
        simp only [idx, ↓reduceIte]
    let f : Fin b → Bool := fun j => xor (boolDot (s.1 j) (bitsOfVec v)) (s.2 j)
    have hf_high : ∀ j : Fin b, k - 1 ≤ j.val → f j = s.2 j := by
      intro j hj
      have hjlt := j.isLt
      refine b2z_injective ?_
      simp only [f, b2z_xor, b2z_boolDot, vecOfBits_bitsOfVec]
      by_cases hjk : k ≤ j.val
      · rw [hdot_high j hjk, zero_add]
      · have hjeq : j = ⟨k - 1, by omega⟩ := by ext; dsimp only; omega
        rw [hjeq, hdot_km1, zero_add]
    have hf_km2 : f ⟨k - 2, by omega⟩ = false := by
      refine b2z_injective ?_
      simp only [f, b2z_xor, b2z_boolDot, vecOfBits_bitsOfVec, hdot_km2, hs.2.2.1]
      decide
    let rem := ∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < k - 2,
      if f j then 2 ^ j.val else 0
    have hrem_lt : rem < 2 ^ (k - 2) := sum_low_bits_lt f (by omega)
    have hval_eq : (affineBitHash b s (bitsOfVec v)).val = L + rem := by
      change (ofBits f).val = L + rem
      unfold ofBits
      dsimp only
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b => k - 1 ≤ j.val)]
      have hhi : (∑ j ∈ Finset.univ.filter fun j : Fin b => k - 1 ≤ j.val,
          if f j then 2 ^ j.val else 0) = L :=
        Finset.sum_congr rfl fun j hj => by rw [hf_high j (Finset.mem_filter.mp hj).2]
      have hlo : (∑ j ∈ Finset.univ.filter fun j : Fin b => ¬ (k - 1 ≤ j.val),
          if f j then 2 ^ j.val else 0) = rem := by
        have hlt : (Finset.univ.filter fun j : Fin b => ¬ (k - 1 ≤ j.val)) =
            insert ⟨k - 2, by omega⟩ (Finset.univ.filter fun j : Fin b => j.val < k - 2) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k - 2, by omega⟩ : Fin b) ∉
            Finset.univ.filter fun j : Fin b => j.val < k - 2 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hlt, Finset.sum_insert hnot, hf_km2]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rfl
      rw [hhi, hlo]
    have hmem_I : affineBitHash b s (bitsOfVec v) ∈ I := by
      refine Finset.mem_image.mpr ⟨rem, Finset.mem_range.mpr hrem_lt, ?_⟩
      ext
      simp only [cyclicSlot, start, hval_eq]
      have hlt2b : L + rem < 2 ^ b := by
        have : 2 ^ (k - 2) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      exact Nat.mod_eq_of_lt hlt2b
    exact ⟨hmem_keys, hmem_I⟩
  have hover : 2 ^ (k - 2) + 2 ^ (k - 3) ≤
      ((keys.map (affineBitHash b s)).filter fun h => decide (h ∈ I)).length := by
    have hflt_map : ((keys.map (affineBitHash b s)).filter fun h => decide (h ∈ I)).length =
        (keys.filter fun x => decide (affineBitHash b s x ∈ I)).length := by
      rw [List.filter_map, List.length_map]
      rfl
    rw [hflt_map]
    have hnodup : (keys.filter fun x => decide (affineBitHash b s x ∈ I)).Nodup :=
      (threeQuarterKeyList_spec b (by omega)).1.filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : GoodV.image bitsOfVec ⊆
        (keys.filter fun x => decide (affineBitHash b s x ∈ I)).toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact hgood_props v hv
    have hinj_bv : Function.Injective (@bitsOfVec b) :=
      Function.LeftInverse.injective (@vecOfBits_bitsOfVec b)
    have hcard_img : (GoodV.image bitsOfVec).card = 3 * 2 ^ (k - 3) := by
      rw [Finset.card_image_of_injective GoodV hinj_bv, hGoodV_card]
    have h3 : 2 ^ (k - 2) + 2 ^ (k - 3) = 3 * 2 ^ (k - 3) := by
      have hkm : k - 2 = (k - 3) + 1 := by omega
      rw [hkm, Nat.pow_succ]; ring
    rw [h3, ← hcard_img]
    exact Finset.card_le_card hsub
  have hcap : 2 ^ (k - 2) + 2 ^ (k - 3) ≤ 2 ^ b := by
    have h1 : 2 ^ (k - 2) + 2 ^ (k - 3) ≤ 2 ^ (k - 1) := by
      have hm1 : k - 1 = (k - 3) + 2 := by omega
      have hm2 : k - 2 = (k - 3) + 1 := by omega
      rw [hm1, hm2, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      omega
    exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hlen : (keys.map (affineBitHash b s)).length < 2 ^ b := by
    rw [List.length_map, (threeQuarterKeyList_spec b (by omega)).2.1]
    have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
      have hbe : b = (b - 2) + 2 := by omega
      conv_lhs => rw [hbe, Nat.pow_add]
      ring
    have hpos : 0 < 2 ^ (b - 2) := Nat.pow_pos (by omega)
    omega
  have hzero_hash : affineBitHash b s (zeroKey b) = ofBits s.2 := by
    unfold affineBitHash
    congr 1
    ext j
    have hdot0 : boolDot (s.1 j) (zeroKey b) = false := by
      refine b2z_injective ?_
      rw [b2z_boolDot]
      unfold z2Dot vecOfBits zeroKey
      simp only [b2z, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [hdot0, Bool.false_xor]
  let r0 := ∑ j ∈ Finset.univ.filter fun j : Fin b => j.val < k - 4,
    if s.2 j then 2 ^ j.val else 0
  have hr0_lt : r0 < 2 ^ (k - 4) := sum_low_bits_lt s.2 (by omega)
  have hzero_val : (affineBitHash b s (zeroKey b)).val = L + 2 ^ (k - 2) + r0 := by
    rw [hzero_hash]
    unfold ofBits
    dsimp only
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin b => k - 1 ≤ j.val)]
    have hlo : (∑ j ∈ Finset.univ.filter fun j : Fin b => ¬ (k - 1 ≤ j.val),
        if s.2 j then 2 ^ j.val else 0) = 2 ^ (k - 2) + r0 := by
      let R0 := Finset.univ.filter fun j : Fin b => j.val < k - 4
      have hset : (Finset.univ.filter fun j : Fin b => ¬ (k - 1 ≤ j.val)) =
          insert ⟨k - 2, by omega⟩ (insert ⟨k - 3, by omega⟩ (insert ⟨k - 4, by omega⟩ R0)) := by
        ext j
        simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hn4 : (⟨k - 4, by omega⟩ : Fin b) ∉ R0 := by
        simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hn3 : (⟨k - 3, by omega⟩ : Fin b) ∉ insert ⟨k - 4, by omega⟩ R0 := by
        simp only [R0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]
        omega
      have hn2 : (⟨k - 2, by omega⟩ : Fin b) ∉
          insert ⟨k - 3, by omega⟩ (insert ⟨k - 4, by omega⟩ R0) := by
        simp only [R0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_insert hn4,
        hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]
      simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      rfl
    rw [hlo, Nat.add_assoc]
  have hzero_slot :
      affineBitHash b s (zeroKey b) = cyclicSlot (2 ^ b) start (2 ^ (k - 2) + r0) := by
    ext
    simp only [cyclicSlot, start, hzero_val, ← Nat.add_assoc]
    have hlt2b : L + 2 ^ (k - 2) + r0 < 2 ^ b := by
      have h1 : 2 ^ (k - 2) + 2 ^ (k - 4) ≤ 2 ^ (k - 1) := by
        have hm1 : k - 1 = (k - 4) + 3 := by omega
        have hm2 : k - 2 = (k - 4) + 2 := by omega
        have h4 : 2 ^ 2 = 4 := rfl
        have h8 : 2 ^ 3 = 8 := rfl
        rw [hm1, hm2, Nat.pow_add, Nat.pow_add, h4, h8]; omega
      omega
    exact (Nat.mod_eq_of_lt hlt2b).symm
  have hocc_run : ∀ t < 2 ^ (k - 4),
      cyclicSlot (2 ^ b) (affineBitHash b s (zeroKey b)) t ∈
        linearProbeOccupiedList (2 ^ b) (keys.map (affineBitHash b s)) := by
    intro t ht
    rw [hzero_slot, ← cyclicSlot_add, Nat.add_assoc]
    have hrt : r0 + t < 2 ^ (k - 3) := by
      have hm : k - 3 = (k - 4) + 1 := by omega
      rw [hm, Nat.pow_succ]; omega
    exact mem_linearProbeOccupiedList_of_overflow (2 ^ b) (keys.map (affineBitHash b s))
      start hcap hlen hover hrt
  have hskip : 2 ^ (k - 4) ≤ skipOccupiedAux (2 ^ b)
      (linearProbeOccupiedList (2 ^ b) (keys.map (affineBitHash b s)))
      (affineBitHash b s (zeroKey b)) (2 ^ b) 0 :=
    le_skipOccupiedAux_of_forall_mem (2 ^ b) _ _
      (Nat.pow_le_pow_right (by omega) (by omega)) hocc_run
  unfold linearProbingProbes
  exact Nat.add_le_add_right hskip 1

/-- **`3`-Wise Independent Linear Probing `Ω(log₂ m)` Lower Bound** (sharpness counterpart to
[PaghPaghRuzic2009]): for every `b ≥ 4` (`m = 2 ^ b`, `n = 3 * 2 ^ (b - 2)`), the average
unsuccessful probe count of `zeroKey b` under `affineBitHash b` is at least `1 + (b - 3) / 256`. -/
theorem affineBitHash_linearProbing_omega_log (b : ℕ) (hb : 4 ≤ b) :
    (256 + (b - 3)) * Fintype.card (AffineSeed b) ≤
      256 * ∑ s : AffineSeed b,
        linearProbingProbes (2 ^ b) (affineBitHash b s)
          (threeQuarterKeyList b (by omega)) (zeroKey b) := by
  classical
  let probes : AffineSeed b → ℕ := fun s =>
    linearProbingProbes (2 ^ b) (affineBitHash b s)
      (threeQuarterKeyList b (by omega)) (zeroKey b)
  let extra : AffineSeed b → ℕ := fun s =>
    skipOccupiedAux (2 ^ b)
      (linearProbeOccupiedList (2 ^ b)
        ((threeQuarterKeyList b (by omega)).map (affineBitHash b s)))
      (affineBitHash b s (zeroKey b)) (2 ^ b) 0
  have hsplit : ∑ s : AffineSeed b, probes s =
      Fintype.card (AffineSeed b) + ∑ s : AffineSeed b, extra s := by
    have heq : ∀ s : AffineSeed b, probes s = 1 + extra s := fun s => by
      simp only [probes, extra, linearProbingProbes]; omega
    rw [Finset.sum_congr rfl (fun s _ => heq s), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.mul_one]
  let F : ℕ → Finset (AffineSeed b) := fun k =>
    if h : 4 ≤ k ∧ k ≤ b then
      Finset.univ.filter fun s : AffineSeed b => InBadEvent b k h.1 h.2 s
    else ∅
  have hdisj : (Finset.Icc 4 b : Set ℕ).PairwiseDisjoint F := by
    intro k₁ hk₁ k₂ hk₂ hne
    have h1 : 4 ≤ k₁ ∧ k₁ ≤ b := Finset.mem_Icc.mp hk₁
    have h2 : 4 ≤ k₂ ∧ k₂ ≤ b := Finset.mem_Icc.mp hk₂
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
    simp only [F, h1, h2, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      at hs₁ hs₂
    by_cases hlt : k₁ < k₂
    · exact inBadEvent_disjoint h1.1 h1.2 h2.1 h2.2 hlt s ⟨hs₁, hs₂⟩
    · exact inBadEvent_disjoint h2.1 h2.2 h1.1 h1.2 (by omega) s ⟨hs₂, hs₁⟩
  have hsum_extra : ∑ k ∈ Finset.Icc 4 b, ∑ s ∈ F k, extra s ≤ ∑ s : AffineSeed b, extra s := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hterm : ∀ k ∈ Finset.Icc 4 b,
      Fintype.card (AffineSeed b) ≤ 256 * ∑ s ∈ F k, extra s := by
    intro k hk
    have hk' : 4 ≤ k ∧ k ≤ b := Finset.mem_Icc.mp hk
    have hle_each : ∀ s ∈ F k, 2 ^ (k - 4) ≤ extra s := by
      intro s hs
      simp only [F, hk', and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hp := probes_ge_on_badEvent hb hk'.1 hk'.2 hs
      unfold linearProbingProbes at hp
      exact Nat.le_of_add_le_add_right hp
    have hsum_k : (F k).card * 2 ^ (k - 4) ≤ ∑ s ∈ F k, extra s := by
      calc
        (F k).card * 2 ^ (k - 4) = ∑ _s ∈ F k, 2 ^ (k - 4) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ s ∈ F k, extra s := Finset.sum_le_sum hle_each
    have hcard_k : Fintype.card (AffineSeed b) ≤ 2 ^ (k + 4) * (F k).card := by
      simpa only [F, hk', and_self, ↓reduceDIte] using card_badEvent_ge hb hk'.1 hk'.2
    have hpow8 : 256 * 2 ^ (k - 4) = 2 ^ (k + 4) := by
      have h256 : 256 = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_add]
      congr 1; omega
    calc
      Fintype.card (AffineSeed b) ≤ 2 ^ (k + 4) * (F k).card := hcard_k
      _ = 256 * ((F k).card * 2 ^ (k - 4)) := by rw [← hpow8]; ring
      _ ≤ 256 * ∑ s ∈ F k, extra s := Nat.mul_le_mul_left 256 hsum_k
  have hsum_all : (b - 3) * Fintype.card (AffineSeed b) ≤ 256 * ∑ s : AffineSeed b, extra s := by
    calc
      (b - 3) * Fintype.card (AffineSeed b) =
          ∑ _k ∈ Finset.Icc 4 b, Fintype.card (AffineSeed b) := by
        have hIcc_card : (Finset.Icc 4 b).card = b - 3 := by
          rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, hIcc_card, smul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 4 b, 256 * ∑ s ∈ F k, extra s := Finset.sum_le_sum hterm
      _ = 256 * ∑ k ∈ Finset.Icc 4 b, ∑ s ∈ F k, extra s := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * ∑ s : AffineSeed b, extra s := Nat.mul_le_mul_left 256 hsum_extra
  rw [hsplit, Nat.mul_add]
  linarith

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
