/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.GeneralABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Palindrome
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Exponential non-commutative ABP and formula lower bounds for the determinant and permanent

This module proves Nisan's exact rank characterization and unconditional exponential lower bounds
for the non-commutative permanent `noncommPermanent K n` and ordered Cayley determinant
`cayleyDeterminant K n` (defined in
`CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition`) over
**every field `K`** (including characteristic `2`), together with non-commutative arithmetic
formula lower bounds for `noncommPermanent`, `cayleyDeterminant`, `palindrome`, and `doubled`
[Nisan1991NonCommutative], [Saptharishi2026Survey]:

1. **Unified permutation-weighted Nisan-matrix rank (`rank_nisanMatrix_permWeighted`):**
   for every nonzero multiplicative character `χ : Equiv.Perm (Fin n) →* K` and every `k + m = n`,
   the partial-derivative matrix `nisanMatrix k m (permWeighted K n χ)` has exact rank
   `Nat.choose n k`. Specializing to `χ = 1` and `χ = sign` yields
   - `(nisanMatrix k m (noncommPermanent K n)).rank = Nat.choose n k`
   - `(nisanMatrix k m (cayleyDeterminant K n)).rank = Nat.choose n k`
   over every field `K`.
2. **Exact optimal ABP size (`2 ^ n` for layered and general ABPs):**
   summing `∑_{k ≤ n} Nat.choose n k = 2 ^ n` via `NoncommABP.isLeast_size` and
   `Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_value_eq` proves that for every `n ≥ 1` and
   every field `K`, the exact minimum vertex count of both a homogeneous layered `NoncommABP` and a
   general unlayered non-homogeneous `LabelledBP (NoncommAffineForm K (Fin (n * n)))` computing
   `noncommPermanent K n` or `cayleyDeterminant K n` is **`2 ^ n`**. In particular, no
   polynomially bounded family of general non-commutative ABPs computes either polynomial.
3. **Unconditional exponential non-commutative arithmetic formula lower bounds:**
   series-parallel compilation of an arithmetic `Formula (arithSignature K) n` into a general
   non-commutative ABP (`Formula.exists_labelledBP`, with at most `max 2 (F.leafSize + 1)` nodes)
   yields over every field `K`:
   - `2 ^ n ≤ F.leafSize + 1` and `2 ^ n ≤ F.size + 2` for every `n ≥ 1` and every non-commutative
     formula computing `noncommPermanent K n` or `cayleyDeterminant K n`, plus superpolynomial
     asymptotic lower bounds against every `Cslib.PolynomiallyBounded` family;
   - `n ^ m + 1 ≤ F.leafSize` (`1 ≤ n`, `1 ≤ m`) and `n ^ m ≤ F.size` (`1 ≤ m`) for every
     non-commutative formula computing `palindrome K (Fin n) m` or `doubled K (Fin n) m`.

## Main definitions

* `Cslib.Circuits.Arithmetic.permWeighted`: row-ordered permutation-weighted polynomial
  `∑ σ, χ σ • X_{0, σ 0} ⋯ X_{n-1, σ (n-1)}`.
* `Cslib.Circuits.Formula.noncommPolynomial`: non-commutative polynomial computed by an arithmetic
  formula in `FreeAlgebra K (Fin n)`.

## Main results

* `Cslib.Circuits.Arithmetic.rank_nisanMatrix_permWeighted`,
  `Cslib.Circuits.Arithmetic.rank_nisanMatrix_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.rank_nisanMatrix_cayleyDeterminant`: exact Nisan-matrix rank
  `Nat.choose n k`.
* `Cslib.Circuits.Arithmetic.NoncommABP.isLeast_size_noncommPermanent`,
  `Cslib.Circuits.Arithmetic.NoncommABP.isLeast_size_cayleyDeterminant`: exact `2 ^ n` vertex count
  for homogeneous layered ABPs.
* `Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_noncommPermanent`,
  `Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_cayleyDeterminant`,
  `Cslib.BranchingPrograms.LabelledBP.eventually_nodes_gt_noncommPermanent`,
  `Cslib.BranchingPrograms.LabelledBP.eventually_nodes_gt_cayleyDeterminant`: exact `2 ^ n` vertex
  count and superpolynomial lower bounds for general ABPs.
* `Cslib.Circuits.Formula.exists_labelledBP`,
  `Cslib.Circuits.Formula.two_pow_le_leafSize_add_one_noncommPermanent`,
  `Cslib.Circuits.Formula.two_pow_le_size_add_two_noncommPermanent`,
  `Cslib.Circuits.Formula.two_pow_le_leafSize_add_one_cayleyDeterminant`,
  `Cslib.Circuits.Formula.two_pow_le_size_add_two_cayleyDeterminant`,
  `Cslib.Circuits.Formula.eventually_leafSize_gt_noncommPermanent`,
  `Cslib.Circuits.Formula.eventually_leafSize_gt_cayleyDeterminant`,
  `Cslib.Circuits.Formula.pow_add_one_le_leafSize_palindrome`,
  `Cslib.Circuits.Formula.pow_le_size_palindrome`,
  `Cslib.Circuits.Formula.pow_add_one_le_leafSize_doubled`,
  `Cslib.Circuits.Formula.pow_le_size_doubled`: formula-to-ABP compilation and exponential
  non-commutative formula lower bounds.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

namespace Cslib.Circuits.Arithmetic

open FreeAlgebra Filter Cslib.BranchingPrograms

/-! ### Permutation-weighted non-commutative polynomials and exact Nisan-matrix ranks -/

section PermWeighted

/-- Row-ordered permutation-weighted polynomial
`∑_{σ ∈ S_n} χ(σ) · X_{0, σ(0)} ⋯ X_{n-1, σ(n-1)}` in `FreeAlgebra K (Fin (n * n))`. -/
@[expose] noncomputable def permWeighted (K : Type*) [CommSemiring K] (n : ℕ)
    (χ : Equiv.Perm (Fin n) →* K) : FreeAlgebra K (Fin (n * n)) :=
  ∑ σ : Equiv.Perm (Fin n),
    χ σ • FreeMonoid.lift (ι K) (FreeMonoid.ofFn fun i : Fin n => finProdFinEquiv (i, σ i))

private def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : FreeMonoid (Fin (n * n)) :=
  FreeMonoid.ofFn fun i : Fin n => finProdFinEquiv (i, σ i)

private theorem permWord_injective {n : ℕ} : Function.Injective (permWord (n := n)) := by
  intro σ τ h
  have hfn := List.ofFn_injective (congrArg FreeMonoid.toList h)
  exact Equiv.ext fun i => congrArg Prod.snd (finProdFinEquiv.injective (congrFun hfn i))

private def signHom (K : Type*) [CommRing K] (n : ℕ) : Equiv.Perm (Fin n) →* K :=
  ((Int.castRingHom K).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign

private theorem signHom_ne_zero {K : Type*} [Field K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    signHom K n σ ≠ 0 := by
  change ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem permWeighted_one (K : Type*) [CommSemiring K] (n : ℕ) :
    permWeighted K n (1 : Equiv.Perm (Fin n) →* K) = noncommPermanent K n := by
  simp [permWeighted, noncommPermanent]

private theorem permWeighted_signHom (K : Type*) [CommRing K] (n : ℕ) :
    permWeighted K n (signHom K n) = cayleyDeterminant K n := by
  simp only [permWeighted, cayleyDeterminant, signHom, MonoidHom.comp_apply, Units.coeHom_apply,
    RingHom.toMonoidHom_eq_coe]
  exact Finset.sum_congr rfl fun σ _ => Int.cast_smul_eq_zsmul K _ _

private theorem coeff_permWeighted_permWord {K : Type*} [CommSemiring K] {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) (σ : Equiv.Perm (Fin n)) :
    coeff (permWord σ) (permWeighted K n χ) = χ σ := by
  classical
  rw [permWeighted, map_sum, Finset.sum_eq_single σ]
  · change coeff (permWord σ) (χ σ • FreeMonoid.lift (ι K) (permWord σ)) = χ σ
    rw [map_smul, coeff_lift_ι, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro τ _ hτσ
    change coeff (permWord σ) (χ τ • FreeMonoid.lift (ι K) (permWord τ)) = 0
    rw [map_smul, coeff_lift_ι,
      Finsupp.single_eq_of_ne' (fun h => hτσ (permWord_injective h)), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ σ) h

private theorem coeff_permWeighted_of_forall_ne {K : Type*} [CommSemiring K] {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) {w : FreeMonoid (Fin (n * n))}
    (hw : ∀ σ : Equiv.Perm (Fin n), w ≠ permWord σ) :
    coeff w (permWeighted K n χ) = 0 := by
  classical
  rw [permWeighted, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  change coeff w (χ σ • FreeMonoid.lift (ι K) (permWord σ)) = 0
  rw [map_smul, coeff_lift_ι, Finsupp.single_eq_of_ne' (hw σ).symm, smul_zero]

private theorem isHomogeneous_permWeighted {K : Type*} [CommSemiring K] {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) : (permWeighted K n χ).IsHomogeneous n :=
  IsHomogeneous.sum _ _ fun σ _ => by
    simpa [permWord] using (isHomogeneous_lift_ι (R := K) (permWord σ)).smul (χ σ)

private theorem permWeighted_ne_zero {K : Type*} [CommSemiring K] [Nontrivial K] {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) : permWeighted K n χ ≠ 0 := by
  intro h
  have h1 := coeff_permWeighted_permWord χ 1
  rw [h, map_zero, map_one] at h1
  exact zero_ne_one h1

/-- `noncommPermanent K n` is homogeneous of degree `n`. -/
theorem isHomogeneous_noncommPermanent (K : Type*) [CommSemiring K] (n : ℕ) :
    (noncommPermanent K n).IsHomogeneous n :=
  permWeighted_one K n ▸ isHomogeneous_permWeighted 1

/-- `cayleyDeterminant K n` is homogeneous of degree `n`. -/
theorem isHomogeneous_cayleyDeterminant (K : Type*) [CommRing K] (n : ℕ) :
    (cayleyDeterminant K n).IsHomogeneous n :=
  permWeighted_signHom K n ▸ isHomogeneous_permWeighted (signHom K n)

/-- `noncommPermanent K n` is nonzero over every nontrivial commutative semiring `K`. -/
theorem noncommPermanent_ne_zero (K : Type*) [CommSemiring K] [Nontrivial K] (n : ℕ) :
    noncommPermanent K n ≠ 0 :=
  permWeighted_one K n ▸ permWeighted_ne_zero 1

/-- `cayleyDeterminant K n` is nonzero over every nontrivial commutative ring `K`. -/
theorem cayleyDeterminant_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    cayleyDeterminant K n ≠ 0 :=
  permWeighted_signHom K n ▸ permWeighted_ne_zero (signHom K n)

private theorem ofFn_mul_ofFn_eq_permWord_iff {n k m : ℕ} (hkm : k + m = n)
    (u : Fin k → Fin (n * n)) (v : Fin m → Fin (n * n)) (σ : Equiv.Perm (Fin n)) :
    FreeMonoid.ofFn u * FreeMonoid.ofFn v = permWord σ ↔
      (∀ i : Fin k, u i = finProdFinEquiv (⟨i.val, by omega⟩, σ ⟨i.val, by omega⟩)) ∧
      (∀ j : Fin m, v j = finProdFinEquiv (⟨k + j.val, by omega⟩, σ ⟨k + j.val, by omega⟩)) := by
  constructor
  · intro h
    have hlist : List.ofFn u ++ List.ofFn v =
        List.ofFn (fun i : Fin n => finProdFinEquiv (i, σ i)) := by
      simpa [FreeMonoid.ofFn, permWord] using congrArg FreeMonoid.toList h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hget := congrArg (fun l => l[i.val]?) hlist
      rw [List.getElem?_append_left (by simp)] at hget
      simp only [List.getElem?_ofFn, i.isLt, show i.val < n by omega, ↓reduceDIte] at hget
      exact Option.some.inj hget
    · have hget := congrArg (fun l => l[k + j.val]?) hlist
      rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left] at hget
      simp only [List.getElem?_ofFn, j.isLt, show k + j.val < n by omega, ↓reduceDIte] at hget
      exact Option.some.inj hget
  · rintro ⟨hu, hv⟩
    have hlist :
        FreeMonoid.toList (FreeMonoid.ofFn u * FreeMonoid.ofFn v) =
          FreeMonoid.toList (permWord σ) := by
      simp only [FreeMonoid.toList_mul, FreeMonoid.ofFn, permWord, FreeMonoid.toList_ofList]
      refine List.ext_getElem (by simp [hkm]) fun t ht₁ _ => ?_
      rw [List.getElem_ofFn]
      by_cases htk : t < k
      · rw [List.getElem_append_left (by simp [htk]), List.getElem_ofFn]
        exact hu ⟨t, htk⟩
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        have hv' := hv ⟨t - k, by simp at ht₁; omega⟩
        simpa [List.length_ofFn, show k + (t - k) = t by omega] using hv'
    exact (FreeMonoid.ofList_toList _).symm.trans
      ((congrArg FreeMonoid.ofList hlist).trans (FreeMonoid.ofList_toList _))

private theorem rank_submatrix_le {K : Type*} [Field K] {α β γ δ : Type} [Finite α]
    (M : Matrix α β K) (r : γ → α) (c : δ → β) :
    (M.submatrix r c).rank ≤ M.rank := by
  have : Fintype α := Fintype.ofFinite α
  rw [← Matrix.cRank_toNat_eq_rank, ← Matrix.cRank_toNat_eq_rank]
  exact Cardinal.toNat_le_toNat (Matrix.cRank_submatrix_le M r c)
    (M.cRank_le_card_height.trans_lt Cardinal.natCast_lt_aleph0)

private theorem card_subtype_card_eq (n k : ℕ) :
    Fintype.card { S : Finset (Fin n) // S.card = k } = Nat.choose n k := by
  classical
  have heq :
      Fintype.card { S : Finset (Fin n) // S.card = k } =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun S => ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩
        invFun := fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def canonPrefix {n k m : ℕ} (hkm : k + m = n)
    (S : { S : Finset (Fin n) // S.card = k }) : Fin k → Fin (n * n) :=
  fun i => finProdFinEquiv (⟨i.val, by omega⟩, S.val.orderEmbOfFin S.property i)

private theorem compl_card_eq {n k m : ℕ} (hkm : k + m = n)
    (S : { S : Finset (Fin n) // S.card = k }) : S.valᶜ.card = m := by
  rw [Finset.card_compl, Fintype.card_fin, S.property]; omega

private def canonSuffix {n k m : ℕ} (hkm : k + m = n)
    (S : { S : Finset (Fin n) // S.card = k }) : Fin m → Fin (n * n) :=
  fun j => finProdFinEquiv (⟨k + j.val, by omega⟩, S.valᶜ.orderEmbOfFin (compl_card_eq hkm S) j)

private def canonPermFun {n k m : ℕ} (hkm : k + m = n)
    (S : { S : Finset (Fin n) // S.card = k }) (i : Fin n) : Fin n :=
  if hi : i.val < k then S.val.orderEmbOfFin S.property ⟨i.val, hi⟩
  else S.valᶜ.orderEmbOfFin (compl_card_eq hkm S) ⟨i.val - k, by omega⟩

private theorem canonPermFun_injective {n k m : ℕ} (hkm : k + m = n)
    (S : { S : Finset (Fin n) // S.card = k }) : Function.Injective (canonPermFun hkm S) := by
  intro i₁ i₂ h
  dsimp only [canonPermFun] at h
  split_ifs at h with h1 h2 h2
  · exact Fin.ext (Fin.mk.inj ((S.val.orderEmbOfFin S.property).injective h))
  · exfalso
    have hm1 := S.val.orderEmbOfFin_mem S.property ⟨i₁.val, h1⟩
    have hm2 := S.valᶜ.orderEmbOfFin_mem (compl_card_eq hkm S) ⟨i₂.val - k, by omega⟩
    exact (Finset.mem_compl.mp (h ▸ hm2)) hm1
  · exfalso
    have hm1 := S.valᶜ.orderEmbOfFin_mem (compl_card_eq hkm S) ⟨i₁.val - k, by omega⟩
    have hm2 := S.val.orderEmbOfFin_mem S.property ⟨i₂.val, h2⟩
    exact (Finset.mem_compl.mp (h ▸ hm1)) hm2
  · have hv := congrArg Fin.val ((S.valᶜ.orderEmbOfFin (compl_card_eq hkm S)).injective h)
    exact Fin.ext (by simp at hv; omega)

private noncomputable def canonPerm {n k m : ℕ} (hkm : k + m = n)
    (S : { S : Finset (Fin n) // S.card = k }) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (canonPermFun hkm S)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨canonPermFun_injective hkm S, rfl⟩)

private theorem submatrix_nisanMatrix_permWeighted_eq_diagonal {K : Type*} [CommSemiring K]
    {n k m : ℕ} (hkm : k + m = n) (χ : Equiv.Perm (Fin n) →* K) :
    (nisanMatrix k m (permWeighted K n χ)).submatrix (canonPrefix hkm) (canonSuffix hkm) =
      Matrix.diagonal (fun S => χ (canonPerm hkm S)) := by
  classical
  ext S T
  rw [Matrix.submatrix_apply, nisanMatrix_apply]
  by_cases hST : S = T
  · subst hST
    rw [Matrix.diagonal_apply_eq]
    have hword : FreeMonoid.ofFn (canonPrefix hkm S) * FreeMonoid.ofFn (canonSuffix hkm S) =
        permWord (canonPerm hkm S) := by
      rw [ofFn_mul_ofFn_eq_permWord_iff hkm]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simp [canonPrefix, canonPerm, canonPermFun, i.isLt]
      · simp [canonSuffix, canonPerm, canonPermFun, show ¬ k + j.val < k by omega]
    rw [hword, coeff_permWeighted_permWord]
  · rw [Matrix.diagonal_apply_ne _ hST]
    refine coeff_permWeighted_of_forall_ne χ fun σ hσ => ?_
    obtain ⟨hu, hv⟩ := (ofFn_mul_ofFn_eq_permWord_iff hkm _ _ _).mp hσ
    have hsub : S.val ⊆ T.val := fun x hx => by
      by_contra hxnot
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin S.val S.property).symm.subset hx
      obtain ⟨j, hj⟩ :=
        (Finset.range_orderEmbOfFin T.valᶜ (compl_card_eq hkm T)).symm.subset
          (Finset.mem_compl.mpr hxnot)
      have hσi : σ ⟨i.val, by omega⟩ = x := by
        simpa [canonPrefix, hi] using (congrArg Prod.snd (finProdFinEquiv.injective (hu i))).symm
      have hσj : σ ⟨k + j.val, by omega⟩ = x := by
        simpa [canonSuffix, hj] using (congrArg Prod.snd (finProdFinEquiv.injective (hv j))).symm
      have heq := congrArg Fin.val (σ.injective (hσi.trans hσj.symm))
      simp at heq
      omega
    exact hST (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, T.property])))

private theorem rank_nisanMatrix_permWeighted_ge {K : Type*} [Field K] {n k m : ℕ}
    (hkm : k + m = n) (χ : Equiv.Perm (Fin n) →* K) (hχ : ∀ σ, χ σ ≠ 0) :
    Nat.choose n k ≤ (nisanMatrix k m (permWeighted K n χ)).rank := by
  classical
  let SubK := { S : Finset (Fin n) // S.card = k }
  have hmul :
      Matrix.diagonal (fun S : SubK => χ (canonPerm hkm S)) *
        Matrix.diagonal (fun S : SubK => (χ (canonPerm hkm S))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext S T
    by_cases h : S = T
    · subst h; simp [mul_inv_cancel₀ (hχ (canonPerm hkm S))]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hdiag_rank :
      Fintype.card SubK ≤ (Matrix.diagonal (fun S : SubK => χ (canonPerm hkm S))).rank := by
    calc Fintype.card SubK = (1 : Matrix SubK SubK K).rank := Matrix.rank_one.symm
      _ = (Matrix.diagonal (fun S : SubK => χ (canonPerm hkm S)) *
            Matrix.diagonal (fun S : SubK => (χ (canonPerm hkm S))⁻¹)).rank := by rw [hmul]
      _ ≤ (Matrix.diagonal (fun S : SubK => χ (canonPerm hkm S))).rank :=
          Matrix.rank_mul_le_left _ _
  calc Nat.choose n k = Fintype.card SubK := (card_subtype_card_eq n k).symm
    _ ≤ (Matrix.diagonal (fun S : SubK => χ (canonPerm hkm S))).rank := hdiag_rank
    _ = ((nisanMatrix k m (permWeighted K n χ)).submatrix
          (canonPrefix hkm) (canonSuffix hkm)).rank := by
        rw [submatrix_nisanMatrix_permWeighted_eq_diagonal]
    _ ≤ (nisanMatrix k m (permWeighted K n χ)).rank :=
        rank_submatrix_le _ (canonPrefix hkm) (canonSuffix hkm)

private theorem exists_permOfCol {n k : ℕ} (col : Fin k → Fin n)
    (hinj : Function.Injective col) :
    let S : Finset (Fin n) := Finset.univ.image col
    let hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    ∃ τ : Equiv.Perm (Fin n),
      (∀ i : Fin k, τ (S.orderEmbOfFin hScard i) = col i) ∧ (∀ x ∉ S, τ x = x) := by
  classical
  intro S hScard
  have hexIdx : ∀ x ∈ S, ∃ i : Fin k, S.orderEmbOfFin hScard i = x := fun x hx =>
    (Finset.range_orderEmbOfFin S hScard).symm.subset hx
  let τFun : Fin n → Fin n := fun x =>
    if hx : x ∈ S then col (Classical.choose (hexIdx x hx)) else x
  have hτ_on : ∀ i : Fin k, τFun (S.orderEmbOfFin hScard i) = col i := fun i => by
    have hmem : S.orderEmbOfFin hScard i ∈ S := S.orderEmbOfFin_mem hScard i
    simp only [τFun, hmem, ↓reduceDIte]
    rw [(S.orderEmbOfFin hScard).injective (Classical.choose_spec (hexIdx _ hmem))]
  have hτ_off : ∀ x ∉ S, τFun x = x := fun x hx => by simp only [τFun, hx, ↓reduceDIte]
  have hτ_inj : Function.Injective τFun := fun x y hxy => by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [τFun, hx, hy, ↓reduceDIte] at hxy
      rw [← Classical.choose_spec (hexIdx x hx), ← Classical.choose_spec (hexIdx y hy), hinj hxy]
    · simp only [τFun, hx, hy, ↓reduceDIte] at hxy
      exact absurd (hxy ▸ Finset.mem_image_of_mem col (Finset.mem_univ _)) hy
    · simp only [τFun, hx, hy, ↓reduceDIte] at hxy
      exact absurd (hxy.symm ▸ Finset.mem_image_of_mem col (Finset.mem_univ _)) hx
    · simpa [τFun, hx, hy] using hxy
  exact ⟨Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ_inj, rfl⟩),
    hτ_on, hτ_off⟩

private theorem ofFn_mul_ofFn_eq_permWord_iff_canon {n k m : ℕ} (hkm : k + m = n)
    (u : Fin k → Fin (n * n)) (v : Fin m → Fin (n * n))
    (hrow : ∀ i : Fin k, (finProdFinEquiv.symm (u i)).1.val = i.val)
    {S : Finset (Fin n)} (hScard : S.card = k) {τ : Equiv.Perm (Fin n)}
    (hτ_on : ∀ i : Fin k, τ (S.orderEmbOfFin hScard i) = (finProdFinEquiv.symm (u i)).2)
    (hτ_off : ∀ x ∉ S, τ x = x) (σ : Equiv.Perm (Fin n)) :
    FreeMonoid.ofFn u * FreeMonoid.ofFn v = permWord (τ * σ) ↔
      FreeMonoid.ofFn (canonPrefix hkm ⟨S, hScard⟩) * FreeMonoid.ofFn v = permWord σ := by
  rw [ofFn_mul_ofFn_eq_permWord_iff hkm, ofFn_mul_ofFn_eq_permWord_iff hkm]
  have hEq : ∀ i : Fin k,
      u i = finProdFinEquiv (⟨i.val, by omega⟩, (finProdFinEquiv.symm (u i)).2) := fun i => by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply (u i)]
    exact congrArg finProdFinEquiv (Prod.ext (Fin.ext (hrow i)) rfl)
  constructor
  · rintro ⟨hu, hv⟩
    have hσu : ∀ i : Fin k, σ ⟨i.val, by omega⟩ = S.orderEmbOfFin hScard i := fun i => by
      have h1 : τ (σ ⟨i.val, by omega⟩) = (finProdFinEquiv.symm (u i)).2 := by
        simpa [Equiv.Perm.mul_apply] using
          (congrArg (fun z => (finProdFinEquiv.symm z).2) (hu i)).symm
      exact τ.injective (h1.trans (hτ_on i).symm)
    refine ⟨fun i => by simp [canonPrefix, hσu i], fun j => ?_⟩
    have hnotS : σ ⟨k + j.val, by omega⟩ ∉ S := fun hmem => by
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin S hScard).symm.subset hmem
      have heq := congrArg Fin.val (σ.injective (hi.symm.trans (hσu i).symm))
      simp at heq
      omega
    have hvj := hv j
    rw [Equiv.Perm.mul_apply, hτ_off _ hnotS] at hvj
    exact hvj
  · rintro ⟨hu, hv⟩
    have hσu : ∀ i : Fin k, σ ⟨i.val, by omega⟩ = S.orderEmbOfFin hScard i := fun i => by
      simpa [canonPrefix] using (congrArg Prod.snd (finProdFinEquiv.injective (hu i))).symm
    refine ⟨fun i => by rw [hEq i, Equiv.Perm.mul_apply, hσu i, hτ_on i], fun j => ?_⟩
    have hnotS : σ ⟨k + j.val, by omega⟩ ∉ S := fun hmem => by
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin S hScard).symm.subset hmem
      have heq := congrArg Fin.val (σ.injective (hi.symm.trans (hσu i).symm))
      simp at heq
      omega
    rw [Equiv.Perm.mul_apply, hτ_off _ hnotS]
    exact hv j

private theorem nisanMatrix_row_mem_span_canon {K : Type*} [Field K] {n k m : ℕ}
    (hkm : k + m = n) (χ : Equiv.Perm (Fin n) →* K) (u : Fin k → Fin (n * n)) :
    let M := nisanMatrix k m (permWeighted K n χ)
    M.row u ∈ Submodule.span K
      (Set.range fun S : { S : Finset (Fin n) // S.card = k } => M.row (canonPrefix hkm S)) := by
  intro M
  by_cases hvalid :
      (∀ i : Fin k, (finProdFinEquiv.symm (u i)).1.val = i.val) ∧
      Function.Injective (fun i : Fin k => (finProdFinEquiv.symm (u i)).2)
  · obtain ⟨hrow, hinj⟩ := hvalid
    let col : Fin k → Fin n := fun i => (finProdFinEquiv.symm (u i)).2
    let S : Finset (Fin n) := Finset.univ.image col
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨τ, hτ_on, hτ_off⟩ := exists_permOfCol col hinj
    have hrow_eq : M.row u = χ τ • M.row (canonPrefix hkm ⟨S, hScard⟩) := by
      funext v
      simp only [Matrix.row, Pi.smul_apply, smul_eq_mul, M, nisanMatrix_apply]
      by_cases hex : ∃ σ : Equiv.Perm (Fin n),
          FreeMonoid.ofFn (canonPrefix hkm ⟨S, hScard⟩) * FreeMonoid.ofFn v = permWord σ
      · obtain ⟨σ, hσ⟩ := hex
        have hσ' :=
          (ofFn_mul_ofFn_eq_permWord_iff_canon hkm u v hrow hScard hτ_on hτ_off σ).mpr hσ
        rw [hσ, hσ', coeff_permWeighted_permWord, coeff_permWeighted_permWord, map_mul]
      · push Not at hex
        rw [coeff_permWeighted_of_forall_ne χ hex, mul_zero]
        refine coeff_permWeighted_of_forall_ne χ fun σ' hσ' => hex (τ⁻¹ * σ') ?_
        have hmul : τ * (τ⁻¹ * σ') = σ' := by simp
        rw [← hmul] at hσ'
        exact (ofFn_mul_ofFn_eq_permWord_iff_canon hkm u v hrow hScard hτ_on hτ_off
          (τ⁻¹ * σ')).mp hσ'
    rw [hrow_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨S, hScard⟩, rfl⟩)
  · have hzero : M.row u = 0 := by
      funext v
      simp only [Matrix.row, Pi.zero_apply, M, nisanMatrix_apply]
      refine coeff_permWeighted_of_forall_ne χ fun σ hσ => hvalid ?_
      have hu := ((ofFn_mul_ofFn_eq_permWord_iff hkm _ _ _).mp hσ).1
      refine ⟨fun i => by rw [hu i]; simp, fun i₁ i₂ h => ?_⟩
      dsimp only at h
      rw [hu i₁, hu i₂] at h
      simp only [Equiv.symm_apply_apply] at h
      exact Fin.ext (Fin.mk.inj (σ.injective h))
    rw [hzero]
    exact Submodule.zero_mem _

private theorem rank_nisanMatrix_permWeighted_le {K : Type*} [Field K] {n k m : ℕ}
    (hkm : k + m = n) (χ : Equiv.Perm (Fin n) →* K) :
    (nisanMatrix k m (permWeighted K n χ)).rank ≤ Nat.choose n k := by
  classical
  let SubK := { S : Finset (Fin n) // S.card = k }
  let M := nisanMatrix k m (permWeighted K n χ)
  have hspan :
      Submodule.span K (Set.range M.row) ≤
        Submodule.span K (Set.range fun S : SubK => M.row (canonPrefix hkm S)) :=
    Submodule.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact nisanMatrix_row_mem_span_canon hkm χ u)
  rw [← Matrix.finrank_span_range_row]
  calc Module.finrank K (Submodule.span K (Set.range M.row))
      ≤ Module.finrank K (Submodule.span K (Set.range fun S : SubK => M.row (canonPrefix hkm S))) :=
        Submodule.finrank_mono hspan
    _ ≤ (Set.range fun S : SubK => M.row (canonPrefix hkm S)).toFinset.card :=
        finrank_span_le_card _
    _ ≤ Fintype.card SubK := by rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = Nat.choose n k := card_subtype_card_eq n k

/-- **Exact Nisan-matrix rank for any nonzero multiplicative permutation character**
[Nisan1991NonCommutative]: for every field `K`, every `k + m = n`, and every monoid homomorphism
`χ : Equiv.Perm (Fin n) →* K` with `∀ σ, χ σ ≠ 0`,
`rank (nisanMatrix k m (permWeighted K n χ)) = Nat.choose n k`. -/
theorem rank_nisanMatrix_permWeighted {K : Type*} [Field K] {n k m : ℕ} (hkm : k + m = n)
    (χ : Equiv.Perm (Fin n) →* K) (hχ : ∀ σ, χ σ ≠ 0) :
    (nisanMatrix k m (permWeighted K n χ)).rank = Nat.choose n k :=
  le_antisymm (rank_nisanMatrix_permWeighted_le hkm χ) (rank_nisanMatrix_permWeighted_ge hkm χ hχ)

/-- **Exact Nisan-matrix rank of the non-commutative permanent** [Nisan1991NonCommutative]:
over every field `K` (including characteristic `2`),
`rank M_k(noncommPermanent K n) = Nat.choose n k`. -/
theorem rank_nisanMatrix_noncommPermanent {K : Type*} [Field K] {n k m : ℕ} (hkm : k + m = n) :
    (nisanMatrix k m (noncommPermanent K n)).rank = Nat.choose n k :=
  permWeighted_one K n ▸ rank_nisanMatrix_permWeighted hkm 1 (fun _ => one_ne_zero)

/-- **Exact Nisan-matrix rank of the ordered Cayley non-commutative determinant**
[Nisan1991NonCommutative]: over every field `K` (including characteristic `2`),
`rank M_k(cayleyDeterminant K n) = Nat.choose n k`. -/
theorem rank_nisanMatrix_cayleyDeterminant {K : Type*} [Field K] {n k m : ℕ} (hkm : k + m = n) :
    (nisanMatrix k m (cayleyDeterminant K n)).rank = Nat.choose n k :=
  permWeighted_signHom K n ▸ rank_nisanMatrix_permWeighted hkm (signHom K n) signHom_ne_zero

/-! ### Exact homogeneous layered and general ABP size (`2 ^ n`) -/

private theorem sum_rank_nisanMatrix_permWeighted {K : Type*} [Field K] {n : ℕ}
    (χ : Equiv.Perm (Fin n) →* K) (hχ : ∀ σ, χ σ ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), (nisanMatrix k (n - k) (permWeighted K n χ)).rank = 2 ^ n := by
  calc ∑ k ∈ Finset.range (n + 1), (nisanMatrix k (n - k) (permWeighted K n χ)).rank
      = ∑ k ∈ Finset.range (n + 1), Nat.choose n k :=
        Finset.sum_congr rfl fun k hk =>
          rank_nisanMatrix_permWeighted (by have := Finset.mem_range.mp hk; omega) χ hχ
    _ = 2 ^ n := Nat.sum_range_choose n

private theorem isLeast_size_permWeighted {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (χ : Equiv.Perm (Fin n) →* K) (hχ : ∀ σ, χ σ ≠ 0) :
    IsLeast
      { s : ℕ | ∃ A : NoncommABP K (Fin (n * n)) n,
        A.polynomial = permWeighted K n χ ∧ A.size = s }
      (2 ^ n) := by
  rw [← sum_rank_nisanMatrix_permWeighted χ hχ]
  exact NoncommABP.isLeast_size (isHomogeneous_permWeighted χ) (permWeighted_ne_zero χ) (by omega)

/-- **Exact homogeneous layered ABP size for `noncommPermanent`** [Nisan1991NonCommutative]:
over every field `K`, for every `n ≥ 1`, the least vertex count of a homogeneous layered
`NoncommABP` computing `noncommPermanent K n` is exactly `2 ^ n`. -/
theorem NoncommABP.isLeast_size_noncommPermanent (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      { s : ℕ | ∃ A : NoncommABP K (Fin (n * n)) n,
        A.polynomial = noncommPermanent K n ∧ A.size = s }
      (2 ^ n) :=
  permWeighted_one K n ▸ isLeast_size_permWeighted hn 1 (fun _ => one_ne_zero)

/-- **Exact homogeneous layered ABP size for `cayleyDeterminant`** [Nisan1991NonCommutative]:
over every field `K`, for every `n ≥ 1`, the least vertex count of a homogeneous layered
`NoncommABP` computing `cayleyDeterminant K n` is exactly `2 ^ n`. -/
theorem NoncommABP.isLeast_size_cayleyDeterminant (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      { s : ℕ | ∃ A : NoncommABP K (Fin (n * n)) n,
        A.polynomial = cayleyDeterminant K n ∧ A.size = s }
      (2 ^ n) :=
  permWeighted_signHom K n ▸ isLeast_size_permWeighted hn (signHom K n) signHom_ne_zero

private theorem isLeast_nodes_permWeighted {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (χ : Equiv.Perm (Fin n) →* K) (hχ : ∀ σ, χ σ ≠ 0) :
    IsLeast
      { s : ℕ | ∃ P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s,
        P.value NoncommAffineForm.value = permWeighted K n χ }
      (2 ^ n) := by
  rw [← sum_rank_nisanMatrix_permWeighted χ hχ]
  exact LabelledBP.isLeast_nodes_value_eq (isHomogeneous_permWeighted χ)
    (permWeighted_ne_zero χ) (by omega)

/-- **Exact general non-commutative ABP size for `noncommPermanent`** [Nisan1991NonCommutative]:
over every field `K` and every `n ≥ 1`, the least vertex count of a general (unlayered,
non-homogeneous) `LabelledBP` over affine forms computing `noncommPermanent K n` is `2 ^ n`. -/
theorem _root_.Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_noncommPermanent
    (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      { s : ℕ | ∃ P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s,
        P.value NoncommAffineForm.value = noncommPermanent K n }
      (2 ^ n) :=
  permWeighted_one K n ▸ isLeast_nodes_permWeighted hn 1 (fun _ => one_ne_zero)

/-- **Exact general non-commutative ABP size for `cayleyDeterminant`** [Nisan1991NonCommutative]:
over every field `K` (including characteristic `2`) and every `n ≥ 1`, the least vertex count of a
general (unlayered, non-homogeneous) `LabelledBP` over affine forms computing
`cayleyDeterminant K n` is `2 ^ n`. -/
theorem _root_.Cslib.BranchingPrograms.LabelledBP.isLeast_nodes_cayleyDeterminant
    (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      { s : ℕ | ∃ P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s,
        P.value NoncommAffineForm.value = cayleyDeterminant K n }
      (2 ^ n) :=
  permWeighted_signHom K n ▸ isLeast_nodes_permWeighted hn (signHom K n) signHom_ne_zero

/-- **Superpolynomial general non-commutative ABP lower bound for `noncommPermanent`:** over every
field `K`, for every polynomially bounded size bound `p`, eventually no general non-commutative ABP
of at most `p n` vertices computes `noncommPermanent K n`. -/
theorem _root_.Cslib.BranchingPrograms.LabelledBP.eventually_nodes_gt_noncommPermanent
    (K : Type*) [Field K] {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ (s : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s),
      P.value NoncommAffineForm.value = noncommPermanent K n → p n < s := by
  filter_upwards [eventually_ge_atTop 1, hp.eventually_lt_two_pow] with n hn hlt s P hP
  exact lt_of_lt_of_le hlt ((LabelledBP.isLeast_nodes_noncommPermanent K hn).2 ⟨P, hP⟩)

/-- **Superpolynomial general non-commutative ABP lower bound for `cayleyDeterminant`:** over every
field `K`, for every polynomially bounded size bound `p`, eventually no general non-commutative ABP
of at most `p n` vertices computes `cayleyDeterminant K n`. -/
theorem _root_.Cslib.BranchingPrograms.LabelledBP.eventually_nodes_gt_cayleyDeterminant
    (K : Type*) [Field K] {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ (s : ℕ) (P : LabelledBP (NoncommAffineForm K (Fin (n * n))) s),
      P.value NoncommAffineForm.value = cayleyDeterminant K n → p n < s := by
  filter_upwards [eventually_ge_atTop 1, hp.eventually_lt_two_pow] with n hn hlt s P hP
  exact lt_of_lt_of_le hlt ((LabelledBP.isLeast_nodes_cayleyDeterminant K hn).2 ⟨P, hP⟩)

end PermWeighted

end Cslib.Circuits.Arithmetic

/-! ### Non-commutative arithmetic formulas: compilation to general ABPs and lower bounds -/

namespace Cslib.Circuits

open FreeAlgebra Filter Cslib.BranchingPrograms Cslib.Circuits.Arithmetic

section FormulaNoncomm

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-- The non-commutative polynomial computed by an arithmetic formula `F` over `arithSignature K`:
`F` evaluated in `FreeAlgebra K (Fin n)` at the variables `ι K`, preserving left-to-right operand
order at every multiplication node. -/
@[expose] noncomputable def Formula.noncommPolynomial (F : Formula (arithSignature K) n) :
    FreeAlgebra K (Fin n) :=
  F.eval (arithInterpretationWith K (algebraMap K _)) (ι K)

/-- `Formula.noncommPolynomial` agrees with `Circuit.noncommPolynomial` of `F.toCircuit`. -/
theorem Formula.noncommPolynomial_toCircuit (F : Formula (arithSignature K) n) :
    F.toCircuit.noncommPolynomial 0 = F.noncommPolynomial := by
  rw [Circuit.noncommPolynomial_eq_eval, Formula.eval_toCircuit]
  rfl

private def affineConst (c : K) : NoncommAffineForm K (Fin n) :=
  ⟨c, 0⟩

private def affineVar (i : Fin n) : NoncommAffineForm K (Fin n) :=
  ⟨0, fun j => if j = i then 1 else 0⟩

private def affineSmul (c : K) (l : NoncommAffineForm K (Fin n)) : NoncommAffineForm K (Fin n) :=
  ⟨c * l.const, fun x => c * l.linear x⟩

private theorem affineConst_value (c : K) :
    (affineConst (n := n) c).value = algebraMap K (FreeAlgebra K (Fin n)) c := by
  simp [affineConst, NoncommAffineForm.value]

private theorem affineVar_value (i : Fin n) :
    (affineVar (K := K) i).value = ι K i := by
  simp [affineVar, NoncommAffineForm.value]

private theorem affineSmul_value (c : K) (l : NoncommAffineForm K (Fin n)) :
    (affineSmul c l).value = algebraMap K (FreeAlgebra K (Fin n)) c * l.value := by
  simp only [affineSmul, NoncommAffineForm.value, map_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_smul, Algebra.smul_def]

private theorem sums_zero {L A : Type*} [Semiring A] (w : L → A) :
    ∀ {m : ℕ} (P : LabelledBP L (m + 1)), P.sums w 0 = 1
  | 0, .target => rfl
  | _ + 1, .node P _ => by
      change (P.node _).sums w (0 : Fin _).castSucc = 1
      rw [LabelledBP.sums_node_castSucc]
      exact sums_zero w P

private theorem value_addConstEdge {m : ℕ} (c : K)
    (Q : LabelledBP (NoncommAffineForm K (Fin n)) (m + 1))
    (edges : List (NoncommAffineForm K (Fin n) × Fin (m + 1))) :
    (Q.node ((affineConst c, 0) :: edges)).value NoncommAffineForm.value =
      algebraMap K (FreeAlgebra K (Fin n)) c + (Q.node edges).value NoncommAffineForm.value := by
  simp [LabelledBP.value, LabelledBP.source, affineConst_value, sums_zero]

private theorem value_smulSourceEdges {m : ℕ} (c : K)
    (Q : LabelledBP (NoncommAffineForm K (Fin n)) (m + 1))
    (edges : List (NoncommAffineForm K (Fin n) × Fin (m + 1))) :
    (Q.node (edges.map fun e => (affineSmul c e.1, e.2))).value NoncommAffineForm.value =
      algebraMap K (FreeAlgebra K (Fin n)) c * (Q.node edges).value NoncommAffineForm.value := by
  simp only [LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last, List.map_map,
    Function.comp_def, affineSmul_value, mul_assoc]
  exact List.sum_map_mul_left _ _ _

private def graftAtSource {L : Type*} {s₁ : ℕ} (P₁ : LabelledBP L (s₁ + 1)) :
    {m : ℕ} → LabelledBP L (m + 1) → LabelledBP L (s₁ + m + 1)
  | 0, .target => P₁
  | _ + 1, .node Q edges =>
      (graftAtSource P₁ Q).node (edges.map fun e => (e.1, Fin.natAdd s₁ e.2))

private theorem sums_graftAtSource {L A : Type*} [Semiring A] (w : L → A) {s₁ : ℕ}
    (P₁ : LabelledBP L (s₁ + 1)) :
    ∀ {m : ℕ} (P₀ : LabelledBP L (m + 1)) (v : Fin (m + 1)),
      (graftAtSource P₁ P₀).sums w (Fin.natAdd s₁ v) = P₀.sums w v * P₁.value w
  | 0, .target, v => by
      fin_cases v
      have hlast : Fin.natAdd s₁ (0 : Fin 1) = P₁.source := by
        cases P₁ <;> ext <;> simp [LabelledBP.source]
      change P₁.sums w (Fin.natAdd s₁ 0) = LabelledBP.target.sums w 0 * P₁.value w
      rw [hlast, LabelledBP.sums_target, one_mul, LabelledBP.value]
  | k + 1, .node Q edges, v => by
      refine Fin.lastCases ?_ (fun u => ?_) v
      · have hlast : Fin.natAdd s₁ (Fin.last (k + 1)) = Fin.last (s₁ + k + 1) := by
          ext; simp [Nat.add_assoc]
        rw [graftAtSource, hlast, LabelledBP.sums_node_last, LabelledBP.sums_node_last,
          List.map_map]
        simp only [Function.comp_def, sums_graftAtSource w P₁ Q, ← mul_assoc]
        exact List.sum_map_mul_right edges (fun e => w e.1 * Q.sums w e.2) (P₁.value w)
      · have hcast : Fin.natAdd s₁ u.castSucc = (Fin.natAdd s₁ u).castSucc := by ext; simp
        rw [graftAtSource, hcast, LabelledBP.sums_node_castSucc, LabelledBP.sums_node_castSucc]
        exact sums_graftAtSource w P₁ Q u

private theorem value_graftAtSource {L A : Type*} [Semiring A] (w : L → A) {s₁ m : ℕ}
    (P₁ : LabelledBP L (s₁ + 1)) (P₀ : LabelledBP L (m + 1)) :
    (graftAtSource P₁ P₀).value w = P₀.value w * P₁.value w := by
  have hsrc : ∀ {r : ℕ} (P : LabelledBP L (r + 1)), P.source = Fin.last r := fun P => by
    cases P <;> rfl
  have hlast : Fin.last (s₁ + m) = Fin.natAdd s₁ (Fin.last m) := by ext; simp
  rw [LabelledBP.value, LabelledBP.value, hsrc (graftAtSource P₁ P₀), hsrc P₀, hlast]
  exact sums_graftAtSource w P₁ P₀ (Fin.last m)

private def shiftTarget {k₀ k₁ : ℕ} (v : Fin (k₁ + 1)) : Fin ((k₀ + 1) + k₁) :=
  Fin.cases 0 (fun j => ⟨k₀ + 1 + j.val, by omega⟩) v

private def graftAtTarget {L : Type*} {k₀ : ℕ} (Q₀ : LabelledBP L (k₀ + 1)) :
    {k₁ : ℕ} → LabelledBP L (k₁ + 1) → LabelledBP L ((k₀ + 1) + k₁)
  | 0, .target => Q₀
  | _ + 1, .node R edges =>
      (graftAtTarget Q₀ R).node (edges.map fun e => (e.1, shiftTarget e.2))

private theorem sums_graftAtTarget_left {L A : Type*} [Semiring A] (w : L → A) {k₀ : ℕ}
    (Q₀ : LabelledBP L (k₀ + 1)) :
    ∀ {k₁ : ℕ} (Q₁ : LabelledBP L (k₁ + 1)) (u : Fin (k₀ + 1)),
      (graftAtTarget Q₀ Q₁).sums w (Fin.castAdd k₁ u) = Q₀.sums w u
  | 0, .target, u => rfl
  | j + 1, .node R edges, u => by
      have hcast : Fin.castAdd (j + 1) u = (Fin.castAdd j u).castSucc := by ext; simp
      rw [graftAtTarget, hcast, LabelledBP.sums_node_castSucc]
      exact sums_graftAtTarget_left w Q₀ R u

private theorem sums_graftAtTarget_right {L A : Type*} [Semiring A] (w : L → A) {k₀ : ℕ}
    (Q₀ : LabelledBP L (k₀ + 1)) :
    ∀ {k₁ : ℕ} (Q₁ : LabelledBP L (k₁ + 1)) (v : Fin (k₁ + 1)),
      (graftAtTarget Q₀ Q₁).sums w (shiftTarget v) = Q₁.sums w v
  | 0, .target, v => by
      fin_cases v
      simpa [graftAtTarget, shiftTarget] using sums_zero w Q₀
  | j + 1, .node R edges, v => by
      refine Fin.lastCases ?_ (fun u => ?_) v
      · have hlast : shiftTarget (k₀ := k₀) (Fin.last (j + 1)) = Fin.last ((k₀ + 1) + j) := by
          ext; simp [shiftTarget, Fin.last]
        rw [graftAtTarget, hlast, LabelledBP.sums_node_last, LabelledBP.sums_node_last,
          List.map_map]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        simp only [Function.comp_apply, sums_graftAtTarget_right w Q₀ R e.2]
      · have hcast : shiftTarget (k₀ := k₀) u.castSucc = (shiftTarget (k₀ := k₀) u).castSucc := by
          refine Fin.cases ?_ (fun i => ?_) u <;> ext <;> simp [shiftTarget]
        rw [graftAtTarget, hcast, LabelledBP.sums_node_castSucc, LabelledBP.sums_node_castSucc]
        exact sums_graftAtTarget_right w Q₀ R u

private theorem value_parallelAdd {L A : Type*} [Semiring A] (w : L → A) {k₀ k₁ : ℕ}
    (Q₀ : LabelledBP L (k₀ + 1)) (e₀ : List (L × Fin (k₀ + 1)))
    (Q₁ : LabelledBP L (k₁ + 1)) (e₁ : List (L × Fin (k₁ + 1))) :
    ((graftAtTarget Q₀ Q₁).node
        (e₀.map (fun e => (e.1, Fin.castAdd k₁ e.2)) ++
          e₁.map (fun e => (e.1, shiftTarget (k₀ := k₀) e.2)))).value w =
      (Q₀.node e₀).value w + (Q₁.node e₁).value w := by
  simp only [LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last,
    List.map_append, List.sum_append, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, sums_graftAtTarget_left w Q₀ Q₁ e.2]
  · congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, sums_graftAtTarget_right w Q₀ Q₁ e.2]

private theorem exists_const_of_leafSize_eq_zero :
    ∀ (F : Formula (arithSignature K) n), F.leafSize = 0 →
      ∃ c : K, F.noncommPolynomial = algebraMap K (FreeAlgebra K (Fin n)) c
  | .input _, h => by simp at h
  | .gate (.const a) _, _ => ⟨a, rfl⟩
  | .gate .add args, h => by
      simp only [Formula.leafSize_gate, arithSignature, Fin.sum_univ_two, Nat.add_eq_zero_iff] at h
      obtain ⟨c₀, hc₀⟩ := exists_const_of_leafSize_eq_zero (args 0) h.1
      obtain ⟨c₁, hc₁⟩ := exists_const_of_leafSize_eq_zero (args 1) h.2
      exact ⟨c₀ + c₁, by
        change (args 0).noncommPolynomial + (args 1).noncommPolynomial = _
        rw [hc₀, hc₁, map_add]⟩
  | .gate .mul args, h => by
      simp only [Formula.leafSize_gate, arithSignature, Fin.sum_univ_two, Nat.add_eq_zero_iff] at h
      obtain ⟨c₀, hc₀⟩ := exists_const_of_leafSize_eq_zero (args 0) h.1
      obtain ⟨c₁, hc₁⟩ := exists_const_of_leafSize_eq_zero (args 1) h.2
      exact ⟨c₀ * c₁, by
        change (args 0).noncommPolynomial * (args 1).noncommPolynomial = _
        rw [hc₀, hc₁, map_mul]⟩

private theorem value_cast {L A : Type*} [Semiring A] (w : L → A) {a b : ℕ} (h : a = b)
    (P : LabelledBP L a) : (h ▸ P).value w = P.value w := by
  subst h; rfl

private theorem value_singleEdge (l : NoncommAffineForm K (Fin n)) :
    (LabelledBP.target.node [(l, 0)]).value NoncommAffineForm.value = l.value := by
  rw [LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last]
  simp

private theorem exists_labelledBP_bin
    {op : FreeAlgebra K (Fin n) → FreeAlgebra K (Fin n) → FreeAlgebra K (Fin n)}
    (hconstL : ∀ {k : ℕ} (c : K) (P : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2)),
      ∃ P' : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2),
        P'.value NoncommAffineForm.value =
          op (algebraMap K _ c) (P.value NoncommAffineForm.value))
    (hconstR : ∀ {k : ℕ} (P : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2)) (c : K),
      ∃ P' : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2),
        P'.value NoncommAffineForm.value =
          op (P.value NoncommAffineForm.value) (algebraMap K _ c))
    (hboth : ∀ {k₀ k₁ : ℕ}
      (P₀ : LabelledBP (NoncommAffineForm K (Fin n)) (k₀ + 2))
      (P₁ : LabelledBP (NoncommAffineForm K (Fin n)) (k₁ + 2)),
      ∃ k ≤ k₀ + k₁ + 1, ∃ P : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2),
        P.value NoncommAffineForm.value =
          op (P₀.value NoncommAffineForm.value) (P₁.value NoncommAffineForm.value))
    {F₀ F₁ : Formula (arithSignature K) n}
    (ih₀ : 1 ≤ F₀.leafSize → ∃ k ≤ F₀.leafSize - 1,
      ∃ P : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2),
        P.value NoncommAffineForm.value = F₀.noncommPolynomial)
    (ih₁ : 1 ≤ F₁.leafSize → ∃ k ≤ F₁.leafSize - 1,
      ∃ P : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2),
        P.value NoncommAffineForm.value = F₁.noncommPolynomial)
    (h : 1 ≤ F₀.leafSize + F₁.leafSize) :
    ∃ k ≤ F₀.leafSize + F₁.leafSize - 1,
      ∃ P : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2),
        P.value NoncommAffineForm.value = op F₀.noncommPolynomial F₁.noncommPolynomial := by
  by_cases h0 : F₀.leafSize = 0
  · obtain ⟨c₀, hc₀⟩ := exists_const_of_leafSize_eq_zero F₀ h0
    obtain ⟨k₁, hk₁, P₁, hP₁⟩ := ih₁ (by omega)
    obtain ⟨P', hP'⟩ := hconstL c₀ P₁
    exact ⟨k₁, by omega, P', by rw [hP', hP₁, hc₀]⟩
  · by_cases h1 : F₁.leafSize = 0
    · obtain ⟨c₁, hc₁⟩ := exists_const_of_leafSize_eq_zero F₁ h1
      obtain ⟨k₀, hk₀, P₀, hP₀⟩ := ih₀ (by omega)
      obtain ⟨P', hP'⟩ := hconstR P₀ c₁
      exact ⟨k₀, by omega, P', by rw [hP', hP₀, hc₁]⟩
    · obtain ⟨k₀, hk₀, P₀, hP₀⟩ := ih₀ (by omega)
      obtain ⟨k₁, hk₁, P₁, hP₁⟩ := ih₁ (by omega)
      obtain ⟨k, hk, P, hP⟩ := hboth P₀ P₁
      exact ⟨k, by omega, P, by rw [hP, hP₀, hP₁]⟩

private theorem exists_labelledBP_of_one_le_leafSize :
    ∀ (F : Formula (arithSignature K) n), 1 ≤ F.leafSize →
      ∃ k ≤ F.leafSize - 1, ∃ P : LabelledBP (NoncommAffineForm K (Fin n)) (k + 2),
        P.value NoncommAffineForm.value = F.noncommPolynomial
  | .input i, _ =>
      ⟨0, le_rfl, LabelledBP.target.node [(affineVar i, 0)], by
        rw [value_singleEdge, affineVar_value]; rfl⟩
  | .gate (.const _) _, h => by simp at h
  | .gate .add args, h => by
      have hleaf : (Formula.gate (σ := arithSignature K) .add args).leafSize =
          (args 0).leafSize + (args 1).leafSize := by
        simp [Formula.leafSize_gate, arithSignature]
      rw [hleaf] at h ⊢
      refine exists_labelledBP_bin (op := (· + ·))
        (fun c P => by
          cases P with
          | node Q e => exact ⟨Q.node ((affineConst c, 0) :: e), value_addConstEdge c Q e⟩)
        (fun P c => by
          cases P with
          | node Q e =>
            exact ⟨Q.node ((affineConst c, 0) :: e), by rw [value_addConstEdge, add_comm]⟩)
        (fun {k₀ k₁} P₀ P₁ => by
          cases P₀ with
          | node Q₀ e₀ =>
            cases P₁ with
            | node Q₁ e₁ =>
              refine ⟨k₀ + k₁, by omega,
                (by omega : k₀ + 1 + k₁ + 1 = k₀ + k₁ + 2) ▸
                  ((graftAtTarget Q₀ Q₁).node
                    (e₀.map (fun e => (e.1, Fin.castAdd k₁ e.2)) ++
                      e₁.map (fun e => (e.1, shiftTarget (k₀ := k₀) e.2)))), ?_⟩
              rw [value_cast, value_parallelAdd])
        (exists_labelledBP_of_one_le_leafSize (args 0))
        (exists_labelledBP_of_one_le_leafSize (args 1)) h
  | .gate .mul args, h => by
      have hleaf : (Formula.gate (σ := arithSignature K) .mul args).leafSize =
          (args 0).leafSize + (args 1).leafSize := by
        simp [Formula.leafSize_gate, arithSignature]
      rw [hleaf] at h ⊢
      refine exists_labelledBP_bin (op := (· * ·))
        (fun c P => by
          cases P with
          | node Q e =>
            exact ⟨Q.node (e.map fun x => (affineSmul c x.1, x.2)), value_smulSourceEdges c Q e⟩)
        (fun P c => by
          cases P with
          | node Q e =>
            exact ⟨Q.node (e.map fun x => (affineSmul c x.1, x.2)), by
              rw [value_smulSourceEdges, Algebra.commutes]⟩)
        (fun {k₀ k₁} P₀ P₁ =>
          ⟨k₁ + k₀ + 1, by omega,
            (by omega : k₁ + 1 + (k₀ + 1) + 1 = k₁ + k₀ + 1 + 2) ▸ graftAtSource P₁ P₀,
            by rw [value_cast, value_graftAtSource]⟩)
        (exists_labelledBP_of_one_le_leafSize (args 0))
        (exists_labelledBP_of_one_le_leafSize (args 1)) h

/-- **Series-parallel compilation of non-commutative arithmetic formulas into general ABPs:**
every arithmetic formula `F` over `arithSignature K` is computed by a general non-commutative ABP
`P : LabelledBP (NoncommAffineForm K (Fin n)) s` with `s ≤ max 2 (F.leafSize + 1)` vertices
(equivalently `s ≤ F.leafSize + 1` whenever `1 ≤ F.leafSize`). -/
theorem Formula.exists_labelledBP (F : Formula (arithSignature K) n) :
    ∃ s ≤ max 2 (F.leafSize + 1), ∃ P : LabelledBP (NoncommAffineForm K (Fin n)) s,
      P.value NoncommAffineForm.value = F.noncommPolynomial := by
  by_cases h0 : F.leafSize = 0
  · obtain ⟨c, hc⟩ := exists_const_of_leafSize_eq_zero F h0
    refine ⟨2, le_max_left _ _, LabelledBP.target.node [(affineConst c, 0)], ?_⟩
    rw [value_singleEdge, affineConst_value, hc]
  · obtain ⟨k, hk, P, hP⟩ := exists_labelledBP_of_one_le_leafSize F (Nat.pos_of_ne_zero h0)
    exact ⟨k + 2, le_trans (by omega) (le_max_right _ _), P, hP⟩

private theorem one_le_leafSize_of_isHomogeneous_ne_zero {d : ℕ} (hd : 1 ≤ d)
    {F : Formula (arithSignature K) n}
    (hhom : F.noncommPolynomial.IsHomogeneous d) (hne : F.noncommPolynomial ≠ 0) :
    1 ≤ F.leafSize := by
  by_contra h0
  obtain ⟨c, hc⟩ := exists_const_of_leafSize_eq_zero F (by omega)
  apply hne
  refine FreeAlgebra.ext_coeff fun w => ?_
  rw [map_zero]
  by_cases hw : w.toList.length = 0
  · exact hhom.coeff_eq_zero (by omega)
  · rw [hc, Algebra.algebraMap_eq_smul_one]
    exact (isHomogeneous_one.smul c).coeff_eq_zero hw

omit [CommSemiring K] in
private theorem leafSize_le_size_add_one (F : Formula (arithSignature K) n) :
    F.leafSize ≤ F.size + 1 := by
  have har : ∀ op : (arithSignature K).Op, (arithSignature K).Arity op ≤ 2 := fun op => by
    cases op <;> simp
  simpa using F.leafSize_le har

end FormulaNoncomm

section FormulaLowerBounds

variable {K : Type*} [Field K]

private theorem two_pow_le_leafSize_add_one_permWeighted {n : ℕ} (hn : 1 ≤ n)
    (χ : Equiv.Perm (Fin n) →* K) (hχ : ∀ σ, χ σ ≠ 0)
    (F : Formula (arithSignature K) (n * n)) (hF : F.noncommPolynomial = permWeighted K n χ) :
    2 ^ n ≤ F.leafSize + 1 := by
  have hleaf : 1 ≤ F.leafSize :=
    one_le_leafSize_of_isHomogeneous_ne_zero hn
      (hF ▸ isHomogeneous_permWeighted χ) (hF ▸ permWeighted_ne_zero χ)
  obtain ⟨s, hs, P, hP⟩ := F.exists_labelledBP
  have hlb : 2 ^ n ≤ s := (isLeast_nodes_permWeighted hn χ hχ).2 ⟨P, hP.trans hF⟩
  omega

/-- **Exponential non-commutative formula lower bound for `noncommPermanent` (leaf-size form)**
[Nisan1991NonCommutative]: over every field `K` and every `n ≥ 1`, any non-commutative arithmetic
formula computing `noncommPermanent K n` satisfies `2 ^ n ≤ F.leafSize + 1`. -/
theorem Formula.two_pow_le_leafSize_add_one_noncommPermanent {n : ℕ} (hn : 1 ≤ n)
    (F : Formula (arithSignature K) (n * n))
    (hF : F.noncommPolynomial = noncommPermanent K n) :
    2 ^ n ≤ F.leafSize + 1 :=
  two_pow_le_leafSize_add_one_permWeighted hn 1 (fun _ => one_ne_zero) F
    (permWeighted_one K n ▸ hF)

/-- **Exponential non-commutative formula lower bound for `noncommPermanent` (operation-node
form):** `2 ^ n ≤ F.size + 2` for every `n ≥ 1` and every field `K`. -/
theorem Formula.two_pow_le_size_add_two_noncommPermanent {n : ℕ} (hn : 1 ≤ n)
    (F : Formula (arithSignature K) (n * n))
    (hF : F.noncommPolynomial = noncommPermanent K n) :
    2 ^ n ≤ F.size + 2 :=
  (F.two_pow_le_leafSize_add_one_noncommPermanent hn hF).trans
    (Nat.add_le_add_right (leafSize_le_size_add_one F) 1)

/-- **Exponential non-commutative formula lower bound for `cayleyDeterminant` (leaf-size form)**
[Nisan1991NonCommutative]: over every field `K` (including characteristic `2`) and every `n ≥ 1`,
any non-commutative arithmetic formula computing `cayleyDeterminant K n` satisfies
`2 ^ n ≤ F.leafSize + 1`. -/
theorem Formula.two_pow_le_leafSize_add_one_cayleyDeterminant {n : ℕ} (hn : 1 ≤ n)
    (F : Formula (arithSignature K) (n * n)) (hF : F.noncommPolynomial = cayleyDeterminant K n) :
    2 ^ n ≤ F.leafSize + 1 :=
  two_pow_le_leafSize_add_one_permWeighted hn (signHom K n) signHom_ne_zero F
    (permWeighted_signHom K n ▸ hF)

/-- **Exponential non-commutative formula lower bound for `cayleyDeterminant` (operation-node
form):** `2 ^ n ≤ F.size + 2` for every `n ≥ 1` and every field `K`. -/
theorem Formula.two_pow_le_size_add_two_cayleyDeterminant {n : ℕ} (hn : 1 ≤ n)
    (F : Formula (arithSignature K) (n * n)) (hF : F.noncommPolynomial = cayleyDeterminant K n) :
    2 ^ n ≤ F.size + 2 :=
  (F.two_pow_le_leafSize_add_one_cayleyDeterminant hn hF).trans
    (Nat.add_le_add_right (leafSize_le_size_add_one F) 1)

/-- **Superpolynomial non-commutative formula lower bound for `noncommPermanent`:** over every field
`K`, for every polynomially bounded `p`, eventually no non-commutative arithmetic formula of leaf
size at most `p n` computes `noncommPermanent K n`. -/
theorem Formula.eventually_leafSize_gt_noncommPermanent (K : Type*) [Field K]
    {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ F : Formula (arithSignature K) (n * n),
      F.noncommPolynomial = noncommPermanent K n → p n < F.leafSize := by
  filter_upwards [eventually_ge_atTop 1,
    (hp.add (Cslib.PolynomiallyBounded.const 1)).eventually_lt_two_pow] with n hn hlt F hF
  have h := F.two_pow_le_leafSize_add_one_noncommPermanent hn hF
  omega

/-- **Superpolynomial non-commutative formula lower bound for `cayleyDeterminant`:** over every
field `K`, for every polynomially bounded `p`, eventually no non-commutative arithmetic formula of
leaf size at most `p n` computes `cayleyDeterminant K n`. -/
theorem Formula.eventually_leafSize_gt_cayleyDeterminant (K : Type*) [Field K]
    {p : ℕ → ℕ} (hp : Cslib.PolynomiallyBounded p) :
    ∀ᶠ n in atTop, ∀ F : Formula (arithSignature K) (n * n),
      F.noncommPolynomial = cayleyDeterminant K n → p n < F.leafSize := by
  filter_upwards [eventually_ge_atTop 1,
    (hp.add (Cslib.PolynomiallyBounded.const 1)).eventually_lt_two_pow] with n hn hlt F hF
  have h := F.two_pow_le_leafSize_add_one_cayleyDeterminant hn hF
  omega

private theorem pow_add_one_le_leafSize_pairedWordPoly {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (σ : (Fin m → Fin n) ≃ (Fin m → Fin n))
    (F : Formula (arithSignature K) n)
    (hF : F.noncommPolynomial = pairedWordPoly (K := K) (σ : (Fin m → Fin n) → Fin m → Fin n)) :
    n ^ m + 1 ≤ F.leafSize := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hhom :
      (pairedWordPoly (K := K) (σ : (Fin m → Fin n) → Fin m → Fin n)).IsHomogeneous (m + m) :=
    isHomogeneous_pairedWordPoly (K := K) σ
  have hne : pairedWordPoly (K := K) (σ : (Fin m → Fin n) → Fin m → Fin n) ≠ 0 :=
    pairedWordPoly_ne_zero (K := K) σ
  have hleaf : 1 ≤ F.leafSize :=
    one_le_leafSize_of_isHomogeneous_ne_zero (by omega) (hF ▸ hhom) (hF ▸ hne)
  obtain ⟨s, hs, P, hP⟩ := F.exists_labelledBP
  have hleast := (LabelledBP.isLeast_nodes_value_eq hhom hne (by omega)).2 ⟨P, hP.trans hF⟩
  have hsub : ({0, m, m + m} : Finset ℕ) ⊆ Finset.range (m + m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum_ge : n ^ m + 2 ≤
      ∑ k ∈ Finset.range (m + m + 1),
        (nisanMatrix k (m + m - k)
          (pairedWordPoly (K := K) (σ : (Fin m → Fin n) → Fin m → Fin n))).rank := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton, Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self,
      rank_nisanMatrix_zero_left hhom hne, rank_nisanMatrix_zero_right hhom hne,
      rank_nisanMatrix_pairedWordPoly (K := K) σ, Fintype.card_fin]
    omega
  omega

/-- **Non-commutative formula lower bound for `palindrome`** [Nisan1991NonCommutative]:
for `n ≥ 1` and `m ≥ 1`, any non-commutative arithmetic formula computing `palindrome K (Fin n) m`
has `leafSize ≥ n ^ m + 1`. -/
theorem Formula.pow_add_one_le_leafSize_palindrome {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = palindrome K (Fin n) m) :
    n ^ m + 1 ≤ F.leafSize :=
  pow_add_one_le_leafSize_pairedWordPoly hn hm
    { toFun := fun a => a ∘ Fin.rev
      invFun := fun a => a ∘ Fin.rev
      left_inv := fun a => funext fun i => by simp
      right_inv := fun a => funext fun i => by simp }
    F (hF.trans (palindrome_eq_pairedWordPoly (K := K) (X := Fin n) m))

/-- Operation-node form `n ^ m ≤ F.size` for non-commutative formulas computing `palindrome`. -/
theorem Formula.pow_le_size_palindrome {n m : ℕ} (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = palindrome K (Fin n) m) :
    n ^ m ≤ F.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.zero_pow hm]
  · have h1 := F.pow_add_one_le_leafSize_palindrome hn hm hF
    have h2 := leafSize_le_size_add_one F
    omega

/-- **Non-commutative formula lower bound for `doubled`** [Nisan1991NonCommutative],
[Saptharishi2026Survey]: for `n ≥ 1` and `m ≥ 1`, any non-commutative arithmetic formula computing
`doubled K (Fin n) m` has `leafSize ≥ n ^ m + 1`. -/
theorem Formula.pow_add_one_le_leafSize_doubled {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = doubled K (Fin n) m) :
    n ^ m + 1 ≤ F.leafSize :=
  pow_add_one_le_leafSize_pairedWordPoly hn hm (Equiv.refl _) F
    (hF.trans (doubled_eq_pairedWordPoly (K := K) (X := Fin n) m))

/-- Operation-node form `n ^ m ≤ F.size` for non-commutative formulas computing `doubled`. -/
theorem Formula.pow_le_size_doubled {n m : ℕ} (hm : 1 ≤ m)
    (F : Formula (arithSignature K) n) (hF : F.noncommPolynomial = doubled K (Fin n) m) :
    n ^ m ≤ F.size := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.zero_pow hm]
  · have h1 := F.pow_add_one_le_leafSize_doubled hn hm hF
    have h2 := leafSize_le_size_add_one F
    omega

end FormulaLowerBounds

end Cslib.Circuits
