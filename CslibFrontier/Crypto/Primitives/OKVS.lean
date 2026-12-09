/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Algorithms.Matching.Edmonds
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Linear Oblivious Key-Value Stores

An *oblivious key-value store* (OKVS) [GarimellaPinkasRosulekTrieuYanai2021] encodes `n` key-value
pairs `(keys i, v i)` into a store `P : Fin m → R` from which every encoded value is recovered as
`decode P (keys i) = v i`, while encoding uniformly random values reveals nothing about the keys.
A *linear* OKVS decodes by the dot product `decode P k = row k ⬝ᵥ P` against a public row vector
`row k : Fin m → R`; encoding solves the linear system `M *ᵥ P = v` for the row matrix
`M = (row (keys i))ᵢ`. The rate of the OKVS is `n / m`.

This module formalizes four layers of linear OKVS:

1. **Affine-fiber encoder.** Given any right inverse `R` of `M` (`M * R = 1`, which exists if and
   only if `M.mulVec` is surjective by `Matrix.mulVec_surjective_iff_exists_right_inverse`), the
   randomized encoder `Cslib.Crypto.OKVS.encodeDist` maps a uniform `u : Fin m → R` to
   `R *ᵥ v + (u - R *ᵥ (M *ᵥ u))`. Its support is the affine fiber `{P | M *ᵥ P = v}`
   (`Cslib.Crypto.OKVS.mem_support_encodeDist_iff`), so every encoded store decodes correctly
   (`Cslib.Crypto.OKVS.encodeDist_correct`). Moreover, encoding uniformly random values produces a
   uniform store (`Cslib.Crypto.OKVS.encodeDist_uniform_of_uniform_values`), unconditionally for
   all `M` and `R` over any finite ring.
2. **Polynomial (Vandermonde) OKVS** (rate one). Rows `(1, k, …, k ^ (n - 1))` form a Vandermonde
   row matrix (`Cslib.Crypto.OKVS.vandermondeOKVS`), which has surjective `mulVec` at any `n`
   distinct keys over a field (`Cslib.Crypto.OKVS.vandermondeOKVS_surjective`).
3. **PaXoS / peeling** [PinkasRosulekTrieuYanai2020]. A matrix admitting a `PeelingOrder` (an
   abstract triangularization with distinct nonzero pivot columns, as produced by peeling the
   2-core of the PaXoS hypergraph) is solved deterministically by back-substitution
   (`Cslib.Crypto.OKVS.PeelingOrder.mulVec_peelingEncode`,
   `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective`).
4. **Matched `k`-sparse linear OKVS.** Keys map to `k`-subsets of `m` slots (`KSubset`,
   `KLeftRegularConfig`) with field weights (`sparseMatrix`, `sparseOKVS`). Whenever the support
   configuration admits a left-perfect matching (`HasLeftPerfectMatching`), reducing the matched
   square submatrix to the Edmonds determinant test
   (`Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le`) via the Schwartz–Zippel lemma
   [Schwartz1980; Zippel1979] bounds the rank-failure probability over uniform field weights by
   `n / |F|` (`Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching`).

## Scope and limitations

* `Cslib.Crypto.OKVS.PeelingOrder` models the output of hypergraph 2-core peeling abstractly;
  probabilistic analysis of when random hypergraphs peel is out of scope.
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching` takes a
  `Cslib.Crypto.OKVS.HasLeftPerfectMatching` hypothesis on the support configuration; random
  bipartite graph orientability thresholds (`c*_k`) establishing that a random `k`-left-regular
  configuration has a left-perfect matching with high probability are out of scope.

## Main definitions

* `Cslib.Crypto.OKVS.LinearOKVS`, `Cslib.Crypto.OKVS.LinearOKVS.decode`,
  `Cslib.Crypto.OKVS.LinearOKVS.rowMatrix`: linear OKVS, decoding, and key-list row matrices.
* `Cslib.Crypto.OKVS.encodeDist`: the randomized affine-fiber encoder.
* `Cslib.Crypto.OKVS.vandermondeOKVS`: the rate-one polynomial OKVS.
* `Cslib.Crypto.OKVS.PeelingOrder`, `Cslib.Crypto.OKVS.PeelingOrder.coeff`,
  `Cslib.Crypto.OKVS.PeelingOrder.peelingEncode`: peeling orders and deterministic
  back-substitution encoding.
* `Cslib.Crypto.OKVS.KSubset`, `Cslib.Crypto.OKVS.KLeftRegularConfig`,
  `Cslib.Crypto.OKVS.HasLeftPerfectMatching`, `Cslib.Crypto.OKVS.sparseMatrix`,
  `Cslib.Crypto.OKVS.sparseOKVS`, `Cslib.Crypto.OKVS.sparseFailProb`: weighted `k`-sparse
  configurations, sparse linear OKVS, and rank-failure probability over uniform weights.

## Main results

* `Cslib.Crypto.OKVS.mem_support_encodeDist_iff`, `Cslib.Crypto.OKVS.encodeDist_correct`:
  affine-fiber support characterization and correctness of the randomized encoder.
* `Cslib.Crypto.OKVS.encodeDist_uniform_of_uniform_values`: perfect obliviousness of
  `encodeDist` on uniformly random values.
* `Cslib.Crypto.OKVS.vandermondeOKVS_surjective`: polynomial OKVS encodes at any distinct keys.
* `Cslib.Crypto.OKVS.PeelingOrder.mulVec_peelingEncode`,
  `Cslib.Crypto.OKVS.PeelingOrder.peelable_surjective`: back-substitution solves peelable systems.
* `Cslib.Crypto.OKVS.sparseFailProb_le_of_hasLeftPerfectMatching`: matched `k`-sparse matrices
  fail full row rank with probability at most `n / |F|`.

## References

* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*][GarimellaPinkasRosulekTrieuYanai2021]
* [B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *PSI from PaXoS: Fast, Malicious Private Set
  Intersection*][PinkasRosulekTrieuYanai2020]
* [J. T. Schwartz, *Fast probabilistic algorithms for verification of polynomial
  identities*][Schwartz1980]
* [R. Zippel, *Probabilistic algorithms for sparse polynomials*][Zippel1979]
-/

public section

open Matrix Cslib.Probability

namespace Cslib.Crypto.OKVS

/-! ### 1. Linear OKVS and the randomized affine-fiber encoder -/

section Core

/-- A *linear oblivious key-value store* (linear OKVS) with `m` slots over `R`: every key `k : K`
maps to a public row vector `row k : Fin m → R`, and a store `P : Fin m → R` is decoded at `k` by
the dot product `row k ⬝ᵥ P`. -/
structure LinearOKVS (K R : Type*) (m : ℕ) where
  /-- The public row vector of a key. -/
  row : K → Fin m → R

namespace LinearOKVS

variable {K R : Type*} {m n : ℕ}

/-- Decoding a store `P` at a key `k`: `decode P k = row k ⬝ᵥ P`. -/
@[expose] def decode [Semiring R] (O : LinearOKVS K R m) (P : Fin m → R) (k : K) : R :=
  O.row k ⬝ᵥ P

/-- The `n × m` row matrix of a key list `keys : Fin n → K`. -/
@[expose] def rowMatrix (O : LinearOKVS K R m) (keys : Fin n → K) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i => O.row (keys i)

/-- Entries of the row matrix. -/
@[simp]
theorem rowMatrix_apply (O : LinearOKVS K R m) (keys : Fin n → K) (i : Fin n) (j : Fin m) :
    O.rowMatrix keys i j = O.row (keys i) j := rfl

/-- Multiplying the row matrix by a store decodes the store at every key. -/
theorem rowMatrix_mulVec [Semiring R] (O : LinearOKVS K R m) (keys : Fin n → K) (P : Fin m → R) :
    O.rowMatrix keys *ᵥ P = fun i => O.decode P (keys i) := rfl

/-- Decoding is additive in the store. -/
@[simp]
theorem decode_add [Semiring R] (O : LinearOKVS K R m) (P Q : Fin m → R) (k : K) :
    O.decode (P + Q) k = O.decode P k + O.decode Q k :=
  dotProduct_add (O.row k) P Q

/-- Decoding commutes with subtraction of stores. -/
@[simp]
theorem decode_sub [Ring R] (O : LinearOKVS K R m) (P Q : Fin m → R) (k : K) :
    O.decode (P - Q) k = O.decode P k - O.decode Q k :=
  dotProduct_sub (O.row k) P Q

/-- Decoding is homogeneous in the store. -/
@[simp]
theorem decode_smul [CommSemiring R] (O : LinearOKVS K R m) (c : R) (P : Fin m → R) (k : K) :
    O.decode (c • P) k = c * O.decode P k :=
  dotProduct_smul c (O.row k) P

end LinearOKVS

variable {R : Type*} [Ring R] {m n : ℕ}

/-- The randomized affine-fiber encoder: map a uniform `u : Fin m → R` to
`Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))`. When `Rinv` is a right inverse of `M`, this lands in the
affine fiber `{P | M *ᵥ P = v}` and attains every point of it (`mem_support_encodeDist_iff`). -/
@[expose] noncomputable def encodeDist [Fintype R] (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) (v : Fin n → R) : PMF (Fin m → R) :=
  (PMF.uniformOfFintype (Fin m → R)).map fun u => Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u))

variable [Fintype R]

/-- The support of `encodeDist M Rinv v` is the image of the affine encoding map. -/
theorem mem_support_encodeDist_iff_exists (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) (v : Fin n → R) (P : Fin m → R) :
    P ∈ (encodeDist M Rinv v).support ↔
      ∃ u : Fin m → R, Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u)) = P := by
  simp [encodeDist]

/-- Every point of the affine fiber `{P | M *ᵥ P = v}` lies in the support of
`encodeDist M Rinv v`. -/
theorem mem_support_encodeDist_of_mulVec_eq (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) {v : Fin n → R} {P : Fin m → R} (hP : M *ᵥ P = v) :
    P ∈ (encodeDist M Rinv v).support :=
  (mem_support_encodeDist_iff_exists M Rinv v P).2 ⟨P, by rw [hP]; abel⟩

/-- With a right inverse, every encoding solves the linear system `M *ᵥ P = v`. -/
theorem mulVec_eq_of_mem_support_encodeDist {M : Matrix (Fin n) (Fin m) R}
    {Rinv : Matrix (Fin m) (Fin n) R} (hR : M * Rinv = 1) {v : Fin n → R} {P : Fin m → R}
    (hP : P ∈ (encodeDist M Rinv v).support) : M *ᵥ P = v := by
  obtain ⟨u, rfl⟩ := (mem_support_encodeDist_iff_exists M Rinv v P).1 hP
  simp [mulVec_add, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hR]

/-- With a right inverse, the support of `encodeDist M Rinv v` is the affine fiber
`{P | M *ᵥ P = v}`. -/
theorem mem_support_encodeDist_iff {M : Matrix (Fin n) (Fin m) R}
    {Rinv : Matrix (Fin m) (Fin n) R} (hR : M * Rinv = 1) (v : Fin n → R) (P : Fin m → R) :
    P ∈ (encodeDist M Rinv v).support ↔ M *ᵥ P = v :=
  ⟨mulVec_eq_of_mem_support_encodeDist hR, mem_support_encodeDist_of_mulVec_eq M Rinv⟩

/-- **Correctness of the linear OKVS encoder**: every encoding of the values `v` at the keys
`keys` decodes to `v i` at `keys i`. -/
theorem encodeDist_correct {K : Type*} (O : LinearOKVS K R m) (keys : Fin n → K)
    {Rinv : Matrix (Fin m) (Fin n) R} (hR : O.rowMatrix keys * Rinv = 1) (v : Fin n → R) :
    ∀ P ∈ (encodeDist (O.rowMatrix keys) Rinv v).support, ∀ i, O.decode P (keys i) = v i := by
  intro P hP i
  exact congrFun (mulVec_eq_of_mem_support_encodeDist hR hP) i

/-- **Perfect obliviousness of the affine-fiber encoder**: encoding uniformly random values
yields a uniformly random store, for every matrix `M` and reconstruction matrix `Rinv`. -/
theorem encodeDist_uniform_of_uniform_values (M : Matrix (Fin n) (Fin m) R)
    (Rinv : Matrix (Fin m) (Fin n) R) :
    (PMF.uniformOfFintype (Fin n → R)).bind (encodeDist M Rinv) =
      PMF.uniformOfFintype (Fin m → R) := by
  rw [show (PMF.uniformOfFintype (Fin n → R)).bind (encodeDist M Rinv) =
      (PMF.uniformOfFintype ((Fin n → R) × (Fin m → R))).map
        (fun p => Rinv *ᵥ p.1 + (p.2 - Rinv *ᵥ (M *ᵥ p.2))) from
    PMF.uniformOfFintype_bind_map (fun v u => Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u)))]
  refine PMF.uniformOfFintype_map_of_shift fun t =>
    ⟨Equiv.addRight (M *ᵥ t, t), fun ⟨v, u⟩ => ?_⟩
  change Rinv *ᵥ (v + M *ᵥ t) + (u + t - Rinv *ᵥ (M *ᵥ (u + t))) =
    Rinv *ᵥ v + (u - Rinv *ᵥ (M *ᵥ u)) + t
  simp only [mulVec_add]
  abel

end Core

/-! ### 2. Polynomial (Vandermonde) OKVS -/

section Vandermonde

/-- The polynomial OKVS of rate one: the row of a key `k` is `(1, k, k², …, k ^ (n - 1))`, so a
store is the coefficient vector of a polynomial of degree `< n` and decoding is evaluation. -/
@[expose] def vandermondeOKVS (R : Type*) [Monoid R] (n : ℕ) : LinearOKVS R R n where
  row k j := k ^ (j : ℕ)

/-- The row matrix of the polynomial OKVS is the Vandermonde matrix of the keys. -/
theorem vandermondeOKVS_rowMatrix {R : Type*} [CommRing R] {n : ℕ} (keys : Fin n → R) :
    (vandermondeOKVS R n).rowMatrix keys = Matrix.vandermonde keys := rfl

/-- The Vandermonde OKVS can encode arbitrary values at any `n` distinct keys over a field. -/
theorem vandermondeOKVS_surjective {F : Type*} [Field F] {n : ℕ} {keys : Fin n → F}
    (hkeys : Function.Injective keys) :
    Function.Surjective ((vandermondeOKVS F n).rowMatrix keys).mulVec := by
  rw [vandermondeOKVS_rowMatrix, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]
  exact det_vandermonde_ne_zero_iff.2 hkeys

end Vandermonde

/-! ### 3. Peelable (triangular) PaXoS matrices and back-substitution -/

section Peeling

variable {F : Type*} [Field F] {n m : ℕ}

/-- A *peeling order* of an `n × m` matrix `M`, as produced by peeling the 2-core of the
PaXoS hypergraph [PinkasRosulekTrieuYanai2020]: rows are listed in the order `σ 0, σ 1, …`, each
row `r` receives a distinct pivot column `π r`, the pivot entry `M (σ i) (π (σ i))` is nonzero,
and row `σ i` vanishes on the pivot columns of all later rows `σ j` (`i < j`). -/
structure PeelingOrder (M : Matrix (Fin n) (Fin m) F) where
  /-- The order in which the rows are peeled. -/
  σ : Equiv.Perm (Fin n)
  /-- The (distinct) pivot column of each row. -/
  π : Fin n ↪ Fin m
  /-- Pivot entries are nonzero. -/
  diag_ne_zero : ∀ i, M (σ i) (π (σ i)) ≠ 0
  /-- A row vanishes on the pivot columns of all later rows. -/
  upper_eq_zero : ∀ i j, i < j → M (σ i) (π (σ j)) = 0

namespace PeelingOrder

variable {M : Matrix (Fin n) (Fin m) F}

/-- Back-substitution coefficients: the value placed on the pivot column of the `i`-th peeled
row, solved from the earlier ones. -/
@[expose] def coeff (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) : F :=
  (v (h.σ i) - ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j) /
    M (h.σ i) (h.π (h.σ i))
termination_by i.val
decreasing_by exact j.property

/-- The defining recursion of the back-substitution coefficients. -/
theorem coeff_eq (h : PeelingOrder M) (v : Fin n → F) (i : Fin n) :
    h.coeff v i = (v (h.σ i) - ∑ j : {j : Fin n // j < i},
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j) / M (h.σ i) (h.π (h.σ i)) := by
  rw [coeff]

/-- The deterministic peeling (back-substitution) encoder: put `coeff v i` on the pivot column of
the `i`-th peeled row and zero elsewhere. -/
@[expose] def peelingEncode (h : PeelingOrder M) (v : Fin n → F) : Fin m → F :=
  ∑ i : Fin n, Pi.single (h.π (h.σ i)) (h.coeff v i)

/-- **Correctness of peeling**: the peeling encoder solves `M *ᵥ P = v`. -/
theorem mulVec_peelingEncode (h : PeelingOrder M) (v : Fin n → F) :
    M *ᵥ h.peelingEncode v = v := by
  funext r
  obtain ⟨i, rfl⟩ := h.σ.surjective r
  have hcol : ∀ j, (M *ᵥ Pi.single (h.π (h.σ j)) (h.coeff v j)) (h.σ i) =
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j := fun j => by
    simp [Matrix.mulVec, dotProduct_single]
  rw [peelingEncode, mulVec_sum, Finset.sum_apply]
  simp only [hcol]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
  have hlow : ∑ j ∈ Finset.univ.filter (· < i), M (h.σ i) (h.π (h.σ j)) * h.coeff v j =
      ∑ j : {j : Fin n // j < i}, M (h.σ i) (h.π (h.σ j)) * h.coeff v j :=
    Finset.sum_subtype _ (by simp) _
  have hhigh : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i),
      M (h.σ i) (h.π (h.σ j)) * h.coeff v j = M (h.σ i) (h.π (h.σ i)) * h.coeff v i := by
    refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
    have hij : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
    simp [h.upper_eq_zero i j hij]
  rw [hlow, hhigh, h.coeff_eq v i, mul_div_cancel₀ _ (h.diag_ne_zero i)]
  abel

/-- A matrix admitting a peeling order has full row rank. -/
theorem peelable_surjective (h : PeelingOrder M) : Function.Surjective M.mulVec :=
  fun v => ⟨h.peelingEncode v, h.mulVec_peelingEncode v⟩

end PeelingOrder

end Peeling

/-! ### 4. Matched `k`-sparse linear OKVS -/

section Sparse

/-- A `k`-element subset of `Fin m`, representing the `k` active slot indices of a key row in a
`k`-sparse linear OKVS. -/
@[ext]
structure KSubset (m k : ℕ) where
  /-- The underlying `k`-element finset of slot indices. -/
  val : Finset (Fin m)
  /-- Cardinality equals `k`. -/
  card_eq : val.card = k

/-- A `k`-left-regular support configuration assigning each of `n` keys a `k`-subset of `m`
slots. -/
abbrev KLeftRegularConfig (n m k : ℕ) : Type :=
  Fin n → KSubset m k

/-- A `k`-left-regular configuration admits a *left-perfect matching* if each of the `n` keys can
be assigned a distinct slot from its own `k`-subset. -/
@[expose] def HasLeftPerfectMatching {n m k : ℕ} (ω : KLeftRegularConfig n m k) : Prop :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, f i ∈ (ω i).val

/-- The weighted sparse matrix of a `k`-left-regular configuration `ω` (rows = keys,
columns = slots) with weights `w`: entry `(i, j)` is `w i j` when `j ∈ (ω i).val` and `0`
otherwise. Only the `k` weights on the support of each row matter. -/
@[expose] def sparseMatrix {R : Type*} [Zero R] {n m k : ℕ} (ω : KLeftRegularConfig n m k)
    (w : Fin n → Fin m → R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => if j ∈ (ω i).val then w i j else 0

/-- The weighted `k`-sparse linear OKVS: a key `x` hashes to a `k`-subset `hashSet x` of the `m`
slots and to weights `hashWeight x`. -/
@[expose] def sparseOKVS {K R : Type*} [Zero R] {m k : ℕ} (hashSet : K → KSubset m k)
    (hashWeight : K → Fin m → R) : LinearOKVS K R m where
  row x j := if j ∈ (hashSet x).val then hashWeight x j else 0

/-- The row matrix of the sparse OKVS on a key list is the weighted sparse matrix of the hashed
configuration. -/
theorem sparseOKVS_rowMatrix {K R : Type*} [Zero R] {n m k : ℕ} (hashSet : K → KSubset m k)
    (hashWeight : K → Fin m → R) (keys : Fin n → K) :
    (sparseOKVS hashSet hashWeight).rowMatrix keys =
      sparseMatrix (hashSet ∘ keys) (hashWeight ∘ keys) := rfl

variable {F : Type*} [Field F] {n m k : ℕ}

/-- If the square submatrix on the columns `f` is invertible, the whole matrix has full row
rank. -/
theorem surjective_mulVec_of_det_submatrix_ne_zero (M : Matrix (Fin n) (Fin m) F)
    (f : Fin n → Fin m) (hdet : (M.submatrix id f).det ≠ 0) : Function.Surjective M.mulVec := by
  have hunit : IsUnit (M.submatrix id f) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨Rinv, hR⟩ := mulVec_surjective_iff_exists_right_inverse.1
    (mulVec_surjective_iff_isUnit.2 hunit)
  refine mulVec_surjective_iff_exists_right_inverse.2
    ⟨(1 : Matrix (Fin m) (Fin m) F).submatrix id f * Rinv, ?_⟩
  rw [← Matrix.mul_assoc]
  have hsub := mul_submatrix_one (Equiv.refl (Fin m)) f M
  simp only [Equiv.coe_refl, Equiv.refl_symm, Function.id_comp] at hsub
  rw [hsub, hR]

/-- The probability, over uniformly random field weights, that the weighted sparse matrix of `ω`
fails to have full row rank. -/
@[expose] noncomputable def sparseFailProb (F : Type*) [Field F] [Fintype F]
    (ω : KLeftRegularConfig n m k) : ℝ :=
  ((PMF.uniformOfFintype (Fin n → Fin m → F)).toOuterMeasure
    {w | ¬ Function.Surjective (sparseMatrix ω w).mulVec}).toReal

/-- The rank-failure probability is nonnegative. -/
theorem sparseFailProb_nonneg [Fintype F] (ω : KLeftRegularConfig n m k) :
    0 ≤ sparseFailProb F ω :=
  ENNReal.toReal_nonneg

/-- The rank-failure probability is at most one. -/
theorem sparseFailProb_le_one [Fintype F] (ω : KLeftRegularConfig n m k) :
    sparseFailProb F ω ≤ 1 :=
  PMF.toOuterMeasure_toReal_le_one _ _

/-- **Full row rank of a random weighted sparse matrix with a left-perfect matching**: if the
configuration `ω` admits a left-perfect matching, then over uniformly random field weights the
sparse matrix fails to have full row rank with probability at most `n / |F|` (by reducing the
matched square submatrix to the Edmonds determinant test
`Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le` via Schwartz–Zippel
[Schwartz1980; Zippel1979]). -/
theorem sparseFailProb_le_of_hasLeftPerfectMatching [Fintype F]
    (ω : KLeftRegularConfig n m k) (hω : HasLeftPerfectMatching ω) :
    sparseFailProb F ω ≤ n / Fintype.card F := by
  classical
  obtain ⟨f, hf, hmem⟩ := hω
  let G : Fin n × Fin n → Bool := fun p => decide (f p.2 ∈ (ω p.1).val)
  let proj : (Fin n → Fin m → F) → (Fin n × Fin n → F) := fun w p => w p.1 (f p.2)
  have hG : Cslib.Circuits.BipartiteMatching.HasPerfectMatching G :=
    ⟨Equiv.refl _, fun i => decide_eq_true (hmem i)⟩
  have hmat : ∀ w, (sparseMatrix ω w).submatrix id f =
      Cslib.Algorithms.Matching.edmondsEval G (proj w) := fun w => by
    ext i j
    simp [sparseMatrix, Cslib.Algorithms.Matching.edmondsEval_apply, G, proj]
  have hproj : (PMF.uniformOfFintype (Fin n → Fin m → F)).map proj =
      PMF.uniformOfFintype (Fin n × Fin n → F) := by
    refine PMF.uniformOfFintype_map_of_shift fun c =>
      ⟨Equiv.addRight fun i => Function.extend f (fun j' => c (i, j')) 0,
        fun w => funext fun p => ?_⟩
    simp [proj, hf.extend_apply]
  have hsub : {w : Fin n → Fin m → F | ¬ Function.Surjective (sparseMatrix ω w).mulVec} ⊆
      proj ⁻¹' {r | (Cslib.Algorithms.Matching.edmondsEval G r).det = 0} := fun w hw => by
    by_contra hne
    exact hw (surjective_mulVec_of_det_submatrix_ne_zero _ f (by rwa [hmat w]))
  have hmono : sparseFailProb F ω ≤
      ((PMF.uniformOfFintype (Fin n × Fin n → F)).toOuterMeasure
        {r | (Cslib.Algorithms.Matching.edmondsEval G r).det = 0}).toReal := by
    rw [sparseFailProb, ← hproj, PMF.toOuterMeasure_map_apply]
    exact PMF.toOuterMeasure_toReal_mono _ hsub
  have hsz := (NNRat.cast_le (K := ℝ)).mpr
    (Cslib.Algorithms.Matching.card_det_edmondsEval_eq_zero_div_le (R := F) hG Finset.univ)
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal] at hmono
  simp only [Set.mem_ofPred_eq, Fintype.card_fun, Nat.cast_pow] at hmono
  simp only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
    NNRat.cast_div, NNRat.cast_pow, NNRat.cast_natCast] at hsz
  exact hmono.trans hsz

end Sparse

end Cslib.Crypto.OKVS
