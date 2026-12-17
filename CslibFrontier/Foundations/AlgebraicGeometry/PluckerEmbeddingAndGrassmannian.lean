/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.PBWGrassmann.GrassmannPlucker
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.SpecialLinearGroup

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Plücker Embedding, Exterior-Power Contraction, and Grassmannian Relations

Formalizes the projective Plücker embedding `Grassmannian K V k → ℙ K (⋀[K]^k V)` over arbitrary
fields `K` and commutative rings `R` ([Harris1992], [Fulton1997], [KleimanLaksov1972]):
1. `Grassmannian K V k`, `pluckerCoords` (indexed by `PlueckerIdx n k`), `pluckerEmbed`, and
   `pluckerEmbed_injective` via the wedge-annihilator subspace `annihilatorSubmodule`.
2. Sylvester–Franke determinant identity `det_exteriorPower_map` over arbitrary commutative rings
   `R`, inducing `exteriorPowerSL`, `matrixSLToExteriorPower`, and `SL`-equivariance of
   `pluckerEmbed`.
3. Coordinate-free exterior contraction `contractVec` from `⋀^r V*` on `⋀^(r + 1) V`, proving
   the contraction–Sylvester–Plücker equivalence `contractVec_wedge_eq_zero_iff_sylvesterPluecker`.
4. Cartan's annihilator criterion `isDecomposable_iff_finrank_annihilatorSubmodule`, the general
   contraction/Sylvester–Plücker characterization of decomposable `k`-vectors, the characteristic
   `≠ 2` exterior-square criterion `ω ∧ ω = 0`, and the characteristic-free `G(2, 4)` Klein
   quadric characterization `kleinQuadric (pluckerCoords b 2 ω) = 0`.

Note on scope: this module works in the projective linear-algebraic setting `ℙ K (⋀[K]^k V)`
(`Projectivization`) rather than scheme-theoretic projective varieties or Zariski-closed subschemes;
all proofs are `Real`-free and `Complex`-free (`assert_not_exists Real`,
`assert_not_exists Complex`). Downstream Schubert-calculus and Grassmannian variety formalizations
are tracked in https://github.com/cslib-community/cslib-frontier/issues/17948 (#17948).

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding.Grassmannian`, `pluckerCoords`,
  `pluckerEmbed`, `wedgeLeft`, `annihilatorSubmodule`, `exteriorPowerEquiv`, `exteriorPowerSL`,
  `matrixSLToExteriorPower`, `contractVec`, `IsDecomposable`.

## Main results

* `Grassmannian.equivProjectivization`, `pluckerCoords_injective`, `pluckerEmbed_injective`,
  `pluckerEmbed_basis_coords`, `det_exteriorPower_map`, `pluckerEmbed_smul_SL`,
  `pluckerEmbed_smul_matrixSL`, `dual_contractVec_eq_pairingDual`,
  `contractVec_wedge_eq_zero_iff_sylvesterPluecker`,
  `isDecomposable_iff_finrank_annihilatorSubmodule`, `isDecomposable_iff_contractVec_wedge`,
  `isDecomposable_iff_sylvesterPluecker`, `isDecomposable_two_iff_wedge_self_eq_zero`,
  `isDecomposable_two_iff_kleinQuadric`.

## References

* [Fulton1997] W. Fulton, *Young Tableaux*, Cambridge University Press, 1997.
* [Harris1992] J. Harris, *Algebraic Geometry: A First Course*, Springer GTM 133, 1992.
* [KleimanLaksov1972] S. L. Kleiman and D. Laksov, "Schubert Calculus", *AMM* 79(10), 1972.
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding

open scoped BigOperators LinearAlgebra.Projectivization Matrix
open Cslib.Algebra.PBWAndGrassmannPlucker

universe u v

/-! ### 1. Grassmannian subspaces and exterior-power Plücker coordinates -/

section Grassmannian

/-- A `k`-dimensional subspace of a `K`-vector space `V`, carrying finiteness so that `k = 0`
characterizes the zero subspace even when `V` is infinite-dimensional. -/
structure Grassmannian (K : Type u) (V : Type v) [DivisionRing K] [AddCommGroup V]
    [Module K V] (k : ℕ) where
  /-- The underlying `K`-linear subspace of `V`. -/
  submodule : Submodule K V
  /-- Finite-dimensionality of `submodule`. -/
  finite : Module.Finite K submodule
  /-- Dimension `Module.finrank K submodule = k`. -/
  finrank_eq : Module.finrank K submodule = k

attribute [instance] Grassmannian.finite

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Extensionality for `Grassmannian K V k`: equality reduces to the underlying submodules. -/
@[ext]
theorem Grassmannian.ext {k : ℕ} {W₁ W₂ : Grassmannian K V k}
    (h : W₁.submodule = W₂.submodule) : W₁ = W₂ := by
  cases W₁; cases W₂; subst h; rfl

/-- In dimension `0`, the Grassmannian has the unique element `⊥`. -/
instance Grassmannian.instUniqueZero : Unique (Grassmannian K V 0) where
  default := ⟨⊥, inferInstance, finrank_bot K V⟩
  uniq W := Grassmannian.ext ((Submodule.finrank_eq_zero).mp W.finrank_eq)

/-- In dimension `1`, `Grassmannian K V 1` is canonically equivalent to `ℙ K V`. -/
def Grassmannian.equivProjectivization (K : Type u) (V : Type v) [DivisionRing K]
    [AddCommGroup V] [Module K V] : Grassmannian K V 1 ≃ ℙ K V where
  toFun W := Projectivization.mk'' W.submodule W.finrank_eq
  invFun p :=
    ⟨p.submodule, Module.finite_of_finrank_pos (by simp [Projectivization.finrank_submodule]),
      p.finrank_submodule⟩
  left_inv W := Grassmannian.ext (Projectivization.submodule_mk'' W.submodule W.finrank_eq)
  right_inv p := Projectivization.mk''_submodule p

@[simp]
theorem Grassmannian.submodule_equivProjectivization (W : Grassmannian K V 1) :
    (Grassmannian.equivProjectivization K V W).submodule = W.submodule :=
  Projectivization.submodule_mk'' W.submodule W.finrank_eq

end Grassmannian

section PluckerCoords

variable {R : Type u} [CommRing R]

private theorem orderEmbOfFin_univ_eq_refl (k : ℕ) :
    Finset.orderEmbOfFin (Finset.univ : Finset (Fin k)) (Finset.card_fin k) =
      RelEmbedding.refl (· ≤ ·) :=
  (Finset.orderEmbOfFin_unique' (Finset.card_fin k) (fun i => Finset.mem_univ i)).symm

/-- Equivalence between strictly increasing `k`-tuples `PlueckerIdx n k` and `k`-element subsets
`Set.powersetCard (Fin n) k`. -/
def pluckerIdxEquivPowersetCard (n k : ℕ) :
    PlueckerIdx n k ≃ Set.powersetCard (Fin n) k where
  toFun I := Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono I.val I.property)
  invFun s :=
    let e := Set.powersetCard.ofFinEmbEquiv.symm s
    ⟨e, fun _ _ h => e.strictMono h⟩
  left_inv I := Subtype.ext (funext fun i => by
    dsimp only; rw [Set.powersetCard.ofFinEmbEquiv.symm_apply_apply]; rfl)
  right_inv s := Set.powersetCard.ofFinEmbEquiv.symm.injective (by
    dsimp only
    rw [show OrderEmbedding.ofStrictMono (⇑(Set.powersetCard.ofFinEmbEquiv.symm s))
        (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono =
      Set.powersetCard.ofFinEmbEquiv.symm s from DFunLike.ext _ _ fun _ => rfl,
      Set.powersetCard.ofFinEmbEquiv.symm_apply_apply])

@[simp]
theorem ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard {n k : ℕ} (I : PlueckerIdx n k) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (pluckerIdxEquivPowersetCard n k I)) = I.val :=
  funext fun i => congrArg (fun (g : Fin k ↪o Fin n) => g i)
    (Set.powersetCard.ofFinEmbEquiv.symm_apply_apply
      (OrderEmbedding.ofStrictMono I.val I.property))

/-- Plücker coordinate vector of `ω : ⋀[R]^k V` relative to `b : Basis (Fin n) R V`, indexed by
`PlueckerIdx n k`. -/
def pluckerCoords {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (k : ℕ) :
    ⋀[R]^k V →ₗ[R] (PlueckerIdx n k → R) where
  toFun ω I := (b.exteriorPower k).repr ω (pluckerIdxEquivPowersetCard n k I)
  map_add' _ _ := funext fun _ => by simp only [map_add, FunLike.coe_add, Pi.add_apply]
  map_smul' _ _ := funext fun _ => by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem pluckerCoords_apply {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (k : ℕ) (ω : ⋀[R]^k V) (I : PlueckerIdx n k) :
    pluckerCoords b k ω I = (b.exteriorPower k).repr ω (pluckerIdxEquivPowersetCard n k I) := by
  unfold pluckerCoords; rfl

theorem pluckerCoords_injective {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (k : ℕ) : Function.Injective (pluckerCoords b k) := by
  intro ω₁ ω₂ h
  refine (b.exteriorPower k).repr.injective (Finsupp.ext fun s => ?_)
  obtain ⟨I, rfl⟩ := (pluckerIdxEquivPowersetCard n k).surjective s; exact congrFun h I

theorem pluckerCoords_basis {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (k : ℕ) (I J : PlueckerIdx n k) :
    pluckerCoords b k (b.exteriorPower k (pluckerIdxEquivPowersetCard n k I)) J =
      if I = J then 1 else 0 := by
  simp only [pluckerCoords_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Equiv.apply_eq_iff_eq, eq_comm]

/-- The `pluckerCoords` of a pure wedge `ιMulti R k v` equal `plueckerMinorVec` of the coordinate
matrix `M i j = b.repr (v i) j`. -/
theorem pluckerCoords_ιMulti {V : Type v} [AddCommGroup V] [Module R V] {n k : ℕ}
    (b : Module.Basis (Fin n) R V) (v : Fin k → V) :
    pluckerCoords b k (exteriorPower.ιMulti R k v) =
      plueckerMinorVec (fun i j => b.repr (v i) j) := by
  funext I
  dsimp [plueckerMinorVec]
  rw [pluckerCoords_apply, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard]
  rfl

private theorem exteriorPower_eq_repr_smul_ιMulti {W : Type v} [AddCommGroup W] [Module R W] {k : ℕ}
    (b : Module.Basis (Fin k) R W) (x : ⋀[R]^k W) :
    let s₀ : Set.powersetCard (Fin k) k := ⟨Finset.univ, by simp⟩
    x = ((b.exteriorPower k).repr x s₀) • exteriorPower.ιMulti R k b := by
  intro s₀
  have huniq : ∀ s : Set.powersetCard (Fin k) k, s = s₀ := fun s =>
    Subtype.ext (Finset.eq_univ_of_card s.val (by rw [s.property, Fintype.card_fin]))
  conv_lhs => rw [← (b.exteriorPower k).sum_repr x]
  rw [Finset.sum_eq_single s₀ (fun s _ hs => absurd (huniq s) hs)
    (fun hnot => absurd (Finset.mem_univ s₀) hnot), exteriorPower.basis_apply,
    exteriorPower.ιMulti_family,
    show Set.powersetCard.ofFinEmbEquiv.symm s₀ = RelEmbedding.refl (· ≤ ·) from
      orderEmbOfFin_univ_eq_refl k]
  rfl

/-- Changing a `k`-tuple `w : Fin k → W` relative to a basis `b : Basis (Fin k) R W` scales
`exteriorPower.ιMulti R k b` by `b.det w`. -/
theorem ιMulti_comp_basis_det {W : Type v} [AddCommGroup W] [Module R W] {k : ℕ}
    (b : Module.Basis (Fin k) R W) (w : Fin k → W) :
    exteriorPower.ιMulti R k w = b.det w • exteriorPower.ιMulti R k b := by
  let s₀ : Set.powersetCard (Fin k) k := ⟨Finset.univ, by simp⟩
  conv_lhs => rw [exteriorPower_eq_repr_smul_ιMulti b (exteriorPower.ιMulti R k w)]
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    show Set.powersetCard.ofFinEmbEquiv.symm s₀ = RelEmbedding.refl (· ≤ ·) from
      orderEmbOfFin_univ_eq_refl k]
  congr 1; rw [Module.Basis.det_apply, ← Matrix.det_transpose]; rfl

/-- Mapping a basis change from `W` into `V` scales the exterior product by `b.det b'`. -/
theorem ιMulti_map_subtype_eq_det_smul {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {k : ℕ} (f : W →ₗ[R] V)
    (b b' : Module.Basis (Fin k) R W) :
    exteriorPower.ιMulti R k (f ∘ b') = b.det b' • exteriorPower.ιMulti R k (f ∘ b) := by
  rw [← exteriorPower.map_apply_ιMulti, ιMulti_comp_basis_det b b', map_smul,
    exteriorPower.map_apply_ιMulti]

end PluckerCoords

/-! ### 2. The Plücker embedding, wedge annihilator, and injectivity -/

section PluckerEmbedding

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

theorem ιMulti_ne_zero_of_linearIndependent {k : ℕ} {v : Fin k → V}
    (hli : LinearIndependent K v) : exteriorPower.ιMulti K k v ≠ 0 := by
  have hnz := (exteriorPower.ιMulti_family_linearIndependent_field k hli).ne_zero
    (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin k) k)
  rw [exteriorPower.ιMulti_family] at hnz
  rwa [show Set.powersetCard.ofFinEmbEquiv.symm
      (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin k) k) = RelEmbedding.refl (· ≤ ·) from
    orderEmbOfFin_univ_eq_refl k] at hnz

private theorem ιMulti_subtype_basis_ne_zero {k : ℕ} (W : Grassmannian K V k)
    (b : Module.Basis (Fin k) K W.submodule) :
    exteriorPower.ιMulti K k (W.submodule.subtype ∘ b) ≠ 0 :=
  ιMulti_ne_zero_of_linearIndependent
    (b.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype)

/-- The classical Plücker embedding `Gr(k, V) → ℙ(⋀^k V)` sending a `k`-dimensional subspace `W`
to the projective class of the `k`-fold exterior product of a basis of `W`. -/
def pluckerEmbed (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (k : ℕ) (W : Grassmannian K V k) : ℙ K (⋀[K]^k V) :=
  let b : Module.Basis (Fin k) K W.submodule :=
    Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  Projectivization.mk K (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b))
    (by exact ιMulti_subtype_basis_ne_zero W b)

/-- `pluckerEmbed K V k W` equals the projective class of `ιMulti K k (W.submodule.subtype ∘ b')`
for every basis `b'` of `W.submodule`. -/
theorem pluckerEmbed_eq_mk_basis {k : ℕ} (W : Grassmannian K V k)
    (b' : Module.Basis (Fin k) K W.submodule)
    (hne : exteriorPower.ιMulti K k (W.submodule.subtype ∘ b') ≠ 0) :
    pluckerEmbed K V k W =
      Projectivization.mk K (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b')) hne := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  change Projectivization.mk K (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b)) _ =
    Projectivization.mk K (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b')) hne
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨b'.det b, (ιMulti_map_subtype_eq_det_smul W.submodule.subtype b' b).symm⟩

/-- `pluckerEmbed K V k W` equals the projective class of `ιMulti K k v` for any linearly
independent `k`-tuple `v` spanning `W.submodule`. -/
theorem pluckerEmbed_eq_mk_span {k : ℕ} (W : Grassmannian K V k) {v : Fin k → V}
    (hli : LinearIndependent K v) (hspan : W.submodule = Submodule.span K (Set.range v))
    (hne : exteriorPower.ιMulti K k v ≠ 0) :
    pluckerEmbed K V k W = Projectivization.mk K (exteriorPower.ιMulti K k v) hne := by
  let b' : Module.Basis (Fin k) K W.submodule :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm)
  have hcomp : W.submodule.subtype ∘ b' = v := by ext i; simp [b', Module.Basis.span_apply]
  convert pluckerEmbed_eq_mk_basis W b' (by rwa [hcomp]) using 2
  rw [hcomp]

/-- The `1`-dimensional line `(pluckerEmbed K V k W).submodule` in `⋀[K]^k V` is the image of
`⋀[K]^k W.submodule` under `exteriorPower.map k W.submodule.subtype`. -/
theorem submodule_pluckerEmbed {k : ℕ} (W : Grassmannian K V k) :
    (pluckerEmbed K V k W).submodule =
      LinearMap.range (exteriorPower.map k W.submodule.subtype) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  rw [pluckerEmbed_eq_mk_basis W b (ιMulti_subtype_basis_ne_zero W b),
    Projectivization.submodule_mk]
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_range]
    exact ⟨exteriorPower.ιMulti K k b, exteriorPower.map_apply_ιMulti _ _⟩
  · rintro _ ⟨x, rfl⟩
    rw [exteriorPower_eq_repr_smul_ιMulti b x, map_smul, exteriorPower.map_apply_ιMulti]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- On `0`-dimensional subspaces, `pluckerEmbed` maps the unique element to `[1]`. -/
theorem pluckerEmbed_zero (W : Grassmannian K V 0) :
    pluckerEmbed K V 0 W = Projectivization.mk K
      ((exteriorPower.zeroEquiv K V).symm 1) (by simp) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  rw [pluckerEmbed_eq_mk_basis W b (ιMulti_subtype_basis_ne_zero W b)]
  congr 1; apply (exteriorPower.zeroEquiv K V).injective; simp [exteriorPower.zeroEquiv_ιMulti]

/-- On `1`-dimensional subspaces, `pluckerEmbed` agrees with `Grassmannian.equivProjectivization`
composed with `(exteriorPower.oneEquiv K V).symm`. -/
theorem pluckerEmbed_one (W : Grassmannian K V 1) :
    pluckerEmbed K V 1 W =
      Projectivization.map (exteriorPower.oneEquiv K V).symm.toLinearMap
        (exteriorPower.oneEquiv K V).symm.injective
        (Grassmannian.equivProjectivization K V W) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  have hb0 : (b 0 : V) ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hsub : Grassmannian.equivProjectivization K V W = Projectivization.mk K (b 0 : V) hb0 :=
    Projectivization.submodule_injective (by
      rw [Grassmannian.submodule_equivProjectivization, Projectivization.submodule_mk]
      exact le_antisymm (fun v hv => Submodule.mem_span_singleton.mpr ⟨b.repr ⟨v, hv⟩ 0,
        congrArg Subtype.val (by simpa [Fin.sum_univ_one] using b.sum_repr ⟨v, hv⟩)⟩)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b 0).property)))
  rw [pluckerEmbed_eq_mk_basis W b (ιMulti_subtype_basis_ne_zero W b), hsub,
    Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by
    rw [one_smul]; apply (exteriorPower.oneEquiv K V).injective
    simp [exteriorPower.oneEquiv_ιMulti]⟩

section WedgeLeft

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Left exterior multiplication `v ↦ (x ↦ v ∧ x)` from `M` into `⋀[R]^k M →ₗ[R] ⋀[R]^(k + 1) M`. -/
def wedgeLeft (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ) :
    M →ₗ[R] ⋀[R]^k M →ₗ[R] ⋀[R]^(k + 1) M :=
  let e : ⋀[R]^(1 + k) M ≃ₗ[R] ⋀[R]^(k + 1) M :=
    LinearEquiv.ofEq _ _ (congrArg (fun d => ⋀[R]^d M) (Nat.add_comm 1 k))
  LinearMap.llcomp R (⋀[R]^k M) _ _ e.toLinearMap ∘ₗ
    (exteriorPower.wedge R M 1 k).comp (exteriorPower.oneEquiv R M).symm.toLinearMap

private theorem oneEquiv_symm_coe (v : M) :
    (((exteriorPower.oneEquiv R M).symm v : ⋀[R]^1 M) : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R v := by
  have h : (exteriorPower.oneEquiv R M).symm v = exteriorPower.ιMulti R 1 (fun _ => v) :=
    (exteriorPower.oneEquiv R M).injective (by simp [exteriorPower.oneEquiv_ιMulti])
  rw [h, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]

@[simp]
theorem wedgeLeft_coe (k : ℕ) (v : M) (ω : ⋀[R]^k M) :
    (wedgeLeft R M k v ω : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R v * (ω : ExteriorAlgebra R M) := by
  change (exteriorPower.wedge R M 1 k ((exteriorPower.oneEquiv R M).symm v) ω :
    ExteriorAlgebra R M) = _
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, oneEquiv_symm_coe]

@[simp]
theorem wedgeLeft_apply_ιMulti (k : ℕ) (v : M) (w : Fin k → M) :
    wedgeLeft R M k v (exteriorPower.ιMulti R k w) =
      exteriorPower.ιMulti R (k + 1) (Fin.cons v w) := by
  apply Subtype.ext
  rw [wedgeLeft_coe]
  simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]
  rfl

@[simp]
theorem wedgeLeft_self_wedgeLeft (k : ℕ) (v : M) (ω : ⋀[R]^k M) :
    wedgeLeft R M (k + 1) v (wedgeLeft R M k v ω) = 0 := by
  apply Subtype.ext
  rw [wedgeLeft_coe, wedgeLeft_coe, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  rfl

end WedgeLeft

/-- The wedge-annihilator subspace `{ v : V | wedgeLeft K V k v ω = 0 }` of `ω : ⋀[K]^k V`. -/
def annihilatorSubmodule (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (k : ℕ) (ω : ⋀[K]^k V) : Submodule K V :=
  LinearMap.ker ((wedgeLeft K V k).flip ω)

theorem mem_annihilatorSubmodule_iff {k : ℕ} (ω : ⋀[K]^k V) (v : V) :
    v ∈ annihilatorSubmodule K V k ω ↔ wedgeLeft K V k v ω = 0 :=
  LinearMap.mem_ker

@[simp]
theorem annihilatorSubmodule_smul {k : ℕ} {c : K} (hc : c ≠ 0) (ω : ⋀[K]^k V) :
    annihilatorSubmodule K V k (c • ω) = annihilatorSubmodule K V k ω := by
  ext v
  simp only [mem_annihilatorSubmodule_iff, map_smul, smul_eq_zero, hc, false_or]

/-- A vector `v : V` lies in a `k`-dimensional subspace `W` if and only if `v ∧ ω_W = 0` in
`⋀[K]^(k + 1) V`. -/
theorem mem_submodule_iff_wedgeLeft_eq_zero {k : ℕ} (W : Grassmannian K V k)
    (b : Module.Basis (Fin k) K W.submodule) (v : V) :
    v ∈ W.submodule ↔
      wedgeLeft K V k v (exteriorPower.ιMulti K k (W.submodule.subtype ∘ b)) = 0 := by
  constructor
  · intro hv
    rw [show v = ∑ i : Fin k, b.repr ⟨v, hv⟩ i • (b i : V) from by
        simpa [-Module.Basis.sum_repr] using congrArg Subtype.val (b.sum_repr ⟨v, hv⟩).symm,
      map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, LinearMap.smul_apply, wedgeLeft_apply_ιMulti,
        (exteriorPower.ιMulti K (k + 1)).map_eq_zero_of_eq _
          (by simp : Fin.cons (α := fun _ => V) (b i : V) (W.submodule.subtype ∘ b) 0 =
            Fin.cons (α := fun _ => V) (b i : V) (W.submodule.subtype ∘ b) i.succ)
          (Fin.succ_ne_zero i).symm, smul_zero]
  · intro hwedge
    by_contra hv_not
    have hliW := b.linearIndependent.map' W.submodule.subtype W.submodule.ker_subtype
    have hli : LinearIndependent K (Fin.cons v (W.submodule.subtype ∘ b)) :=
      hliW.finCons' v (W.submodule.subtype ∘ b) fun c y hy hcy => by_contra fun hc0 => by
        rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
          Submodule.range_subtype] at hy
        exact hv_not (by
          rw [← one_smul K v, ← inv_mul_cancel₀ hc0, mul_smul, eq_neg_of_add_eq_zero_left hcy,
            smul_neg]
          exact W.submodule.neg_mem (W.submodule.smul_mem c⁻¹ hy))
    rw [wedgeLeft_apply_ιMulti] at hwedge
    exact ιMulti_ne_zero_of_linearIndependent hli hwedge

/-- The wedge-annihilator of `(pluckerEmbed K V k W).rep` recovers `W.submodule`. -/
theorem annihilatorSubmodule_rep_pluckerEmbed {k : ℕ} (W : Grassmannian K V k) :
    annihilatorSubmodule K V k (pluckerEmbed K V k W).rep = W.submodule := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  have hmk := Projectivization.mk_rep (pluckerEmbed K V k W)
  rw [pluckerEmbed_eq_mk_basis W b (ιMulti_subtype_basis_ne_zero W b)] at hmk ⊢
  rw [Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨a, ha⟩ := hmk
  rw [← ha, Units.smul_def, annihilatorSubmodule_smul a.ne_zero]
  ext v; exact (mem_submodule_iff_wedgeLeft_eq_zero W b v).symm

/-- Injectivity of the Plücker embedding `Grassmannian K V k → ℙ K (⋀[K]^k V)` over any field
`K` and arbitrary `K`-vector space `V`. -/
theorem pluckerEmbed_injective (k : ℕ) : Function.Injective (pluckerEmbed K V k) := fun W₁ W₂ h =>
  Grassmannian.ext (by
    rw [← annihilatorSubmodule_rep_pluckerEmbed W₁, ← annihilatorSubmodule_rep_pluckerEmbed W₂, h])

/-- In an ordered basis `e : Basis (Fin n) K V`, the `k`-fold exterior product of the rows of a
full-row-rank `k × n` matrix `M` has `pluckerCoords` equal to `plueckerMinorVec M` and represents
the Plücker image of the row span of `M`. -/
theorem pluckerEmbed_basis_coords {n k : ℕ} (e : Module.Basis (Fin n) K V)
    (M : Matrix (Fin k) (Fin n) K) (hM : Function.Injective M.vecMul) :
    let v : Fin k → V := fun i => ∑ j : Fin n, M i j • e j
    ∃ (hli : LinearIndependent K v) (hne : exteriorPower.ιMulti K k v ≠ 0),
      pluckerCoords e k (exteriorPower.ιMulti K k v) = plueckerMinorVec M ∧
      pluckerEmbed K V k (⟨Submodule.span K (Set.range v),
        Module.Finite.span_of_finite K (Set.finite_range v),
        (finrank_span_eq_card hli).trans (Fintype.card_fin k)⟩) =
        Projectivization.mk K (exteriorPower.ιMulti K k v) hne := by
  intro v
  have hcoord_v (i : Fin k) (j : Fin n) : e.repr (v i) j = M i j := by
    simp [v, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun c hc => by
    have hc' : M.vecMul c = 0 := funext fun j => by
      simpa [map_sum, map_smul, hcoord_v, Matrix.vecMul, dotProduct, mul_comm] using
        congrArg (fun x => e.repr x j) hc
    exact congrFun (hM (hc'.trans (Matrix.zero_vecMul M).symm))
  exact ⟨hli, ιMulti_ne_zero_of_linearIndependent hli,
    by rw [pluckerCoords_ιMulti]; congr 1; exact funext fun i => funext (hcoord_v i),
    pluckerEmbed_eq_mk_span _ hli rfl _⟩

end PluckerEmbedding

/-! ### 3. Sylvester–Franke determinant of `⋀^k f` and `SL` equivariance -/

section ExteriorDeterminantAndSL

variable {R : Type u} [CommRing R]

/-- A linear equivalence `M ≃ₗ[R] N` induces a linear equivalence `⋀[R]^k M ≃ₗ[R] ⋀[R]^k N`. -/
def exteriorPowerEquiv (R : Type u) {M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℕ) (e : M ≃ₗ[R] N) :
    ⋀[R]^k M ≃ₗ[R] ⋀[R]^k N :=
  LinearEquiv.ofLinearMap (exteriorPower.map k e.toLinearMap)
    (exteriorPower.map k e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

@[simp]
theorem exteriorPowerEquiv_toLinearMap {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℕ) (e : M ≃ₗ[R] N) :
    (exteriorPowerEquiv R k e : ⋀[R]^k M →ₗ[R] ⋀[R]^k N) =
      exteriorPower.map k (e : M →ₗ[R] N) := by rfl

@[simp]
theorem exteriorPowerEquiv_apply_ιMulti {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (k : ℕ) (e : M ≃ₗ[R] N) (v : Fin k → M) :
    exteriorPowerEquiv R k e (exteriorPower.ιMulti R k v) =
      exteriorPower.ιMulti R k (e ∘ v) :=
  exteriorPower.map_apply_ιMulti _ _

@[simp]
theorem exteriorPowerEquiv_refl {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ) :
    exteriorPowerEquiv R k (LinearEquiv.refl R M) = LinearEquiv.refl R (⋀[R]^k M) :=
  LinearEquiv.toLinearMap_injective (by simp)

private def minorDetMatrix {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) R :=
  fun s' s => (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm s')
    (Set.powersetCard.ofFinEmbEquiv.symm s)).det

private theorem minorDetMatrix_map {n : ℕ} (k : ℕ) {S : Type*} [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin n) (Fin n) R) :
    minorDetMatrix k (A.map φ) = (minorDetMatrix k A).map φ := by
  ext s' s
  rw [minorDetMatrix, Matrix.map_apply, minorDetMatrix]
  exact (RingHom.map_det φ _).symm

private theorem toMatrix_exteriorPower_map {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (b : Module.Basis (Fin n) R M) (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (Matrix.toLin b b A)) =
      minorDetMatrix k A := by
  ext s' s
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, minorDetMatrix, ← Matrix.det_transpose]
  congr 1; ext a c; simp [Matrix.toLin_self, Finsupp.single_apply]

private theorem minorDetMatrix_diagonal_det {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (D : Fin n → R) :
    (minorDetMatrix k (Matrix.diagonal D)).det =
      (Matrix.diagonal D).det ^ (n - 1).choose (k - 1) := by
  have hdiag : minorDetMatrix k (Matrix.diagonal D) =
      Matrix.diagonal (fun s : Set.powersetCard (Fin n) k => ∏ i ∈ s.val, D i) := by
    ext s' s
    by_cases hss : s' = s
    · subst hss
      let e := Set.powersetCard.ofFinEmbEquiv.symm s'
      have himg : Finset.univ.image e = s'.val := Finset.ext fun j => by
        rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and]
        exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s' j
      rw [minorDetMatrix, Matrix.diagonal_apply_eq,
        show (Matrix.diagonal D).submatrix e e = Matrix.diagonal (D ∘ e) from by
          ext a b; simp [Matrix.diagonal_apply, e.injective.eq_iff],
        Matrix.det_diagonal, ← himg, Finset.prod_image (fun _ _ _ _ h => e.injective h)]
      rfl
    · obtain ⟨j, hjs', hjs⟩ := Finset.not_subset.mp fun hsub =>
        hss (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s.property, s'.property])))
      obtain ⟨row, hrow⟩ :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s' j).mpr hjs'
      rw [minorDetMatrix, Matrix.diagonal_apply_ne _ hss]
      exact Matrix.det_eq_zero_of_row_eq_zero row fun col => Matrix.diagonal_apply_ne _ fun heq =>
        hjs ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp
          ⟨col, (hrow.symm.trans heq).symm⟩)
  rw [hdiag, Matrix.det_diagonal, Matrix.det_diagonal]
  simp_rw [show ∀ s : Set.powersetCard (Fin n) k,
      ∏ i ∈ s.val, D i = ∏ i : Fin n, if i ∈ s.val then D i else 1 from fun s => by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  let e : { s : Set.powersetCard (Fin n) k // i ∈ s.val } ≃
      ((Finset.univ.erase i).powersetCard (k - 1)) :=
    { toFun := fun s => ⟨s.val.val.erase i, Finset.mem_powersetCard.mpr
        ⟨fun _ hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
          by rw [Finset.card_erase_of_mem s.property, s.val.property]⟩⟩
      invFun := fun t => ⟨⟨insert i t.val, by
        have ht := Finset.mem_powersetCard.mp t.property
        change (insert i t.val).card = k
        rw [Finset.card_insert_of_notMem fun h => (Finset.mem_erase.mp (ht.1 h)).1 rfl, ht.2,
          Nat.sub_add_cancel hk]⟩, Finset.mem_insert_self _ _⟩
      left_inv := fun s => Subtype.ext (Subtype.ext (Finset.insert_erase s.property))
      right_inv := fun t => Subtype.ext (Finset.erase_insert fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp t.property).1 h)).1 rfl) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private theorem transvection_toLin_comp {n k : ℕ} (t : Matrix.TransvectionStruct (Fin n) R)
    (e : Fin k ↪o Fin n) {rj : Fin k} (hrj : e rj = t.j) :
    (Matrix.toLin (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) t.toMatrix ∘
        Pi.basisFun R (Fin n)) ∘ e =
      Function.update (Pi.basisFun R (Fin n) ∘ e) rj
        (Pi.basisFun R (Fin n) t.j + t.c • Pi.basisFun R (Fin n) t.i) := funext fun r => by
  dsimp only [Function.comp_apply]
  rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, map_add, LinearMap.add_apply,
    Matrix.toLin_one, LinearMap.id_apply, Matrix.toLin_self]
  by_cases hr : r = rj
  · subst hr; simp [hrj, Matrix.single_apply]
  · simp [show e r ≠ t.j from fun h => hr (e.injective (h.trans hrj.symm)), Ne.symm, hr]

private theorem update_basis_comp_eq {n k : ℕ} (e : Fin k ↪o Fin n)
    {rj : Fin k} {tj : Fin n} (hrj : e rj = tj) :
    Function.update (Pi.basisFun R (Fin n) ∘ e) rj (Pi.basisFun R (Fin n) tj) =
      Pi.basisFun R (Fin n) ∘ e :=
  funext fun a => by by_cases ha : a = rj <;> simp [ha, hrj]

private theorem transvection_col_not_p {n k : ℕ} (t : Matrix.TransvectionStruct (Fin n) R)
    (s : Set.powersetCard (Fin n) k) (hs : ¬ (t.j ∈ s.val ∧ t.i ∉ s.val)) :
    exteriorPower.map k
        (Matrix.toLin (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) t.toMatrix)
        ((Pi.basisFun R (Fin n)).exteriorPower k s) =
      (Pi.basisFun R (Fin n)).exteriorPower k s := by
  rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family]
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  by_cases hj : t.j ∈ s.val
  · have hi : t.i ∈ s.val := by tauto
    obtain ⟨rj, hrj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s t.j).mpr hj
    obtain ⟨ri, hri⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s t.i).mpr hi
    have hrij : ri ≠ rj := fun h => t.hij (by rw [← hri, h, hrj])
    have h0 : exteriorPower.ιMulti R k
        (Function.update (Pi.basisFun R (Fin n) ∘ e) rj (Pi.basisFun R (Fin n) t.i)) = 0 :=
      (exteriorPower.ιMulti R k).map_eq_zero_of_eq _
        (by dsimp only [e]; simp [Function.update_of_ne hrij, hri]) hrij
    rw [transvection_toLin_comp t e hrj, AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul, update_basis_comp_eq e hrj, h0, smul_zero, add_zero]; rfl
  · rw [show (Matrix.toLin (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) t.toMatrix ∘
        Pi.basisFun R (Fin n)) ∘ e = Pi.basisFun R (Fin n) ∘ e from funext fun r => by
      have hne : e r ≠ t.j := fun h =>
        hj (h ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨r, rfl⟩)
      dsimp only [Function.comp_apply]
      rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, map_add, LinearMap.add_apply,
        Matrix.toLin_one, LinearMap.id_apply, Matrix.toLin_self]
      simp [hne.symm]]
    rfl

private theorem minorDetMatrix_transvection_det {n : ℕ} (k : ℕ)
    (t : Matrix.TransvectionStruct (Fin n) R) :
    (minorDetMatrix k t.toMatrix).det = 1 := by
  classical
  let b := Pi.basisFun R (Fin n)
  let M := minorDetMatrix k t.toMatrix
  let p : Set.powersetCard (Fin n) k → Prop := fun s => t.j ∈ s.val ∧ t.i ∉ s.val
  have hM_eq (s' s : Set.powersetCard (Fin n) k) : M s' s = (b.exteriorPower k).repr
      (exteriorPower.map k (Matrix.toLin b b t.toMatrix) (b.exteriorPower k s)) s' := by
    rw [← LinearMap.toMatrix_apply, toMatrix_exteriorPower_map]
  have hzero_21 : ∀ s', p s' → ∀ s, ¬ p s → M s' s = 0 := fun s' hs' s hs => by
    rw [hM_eq, transvection_col_not_p t s hs, Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne (fun heq => hs (heq.symm ▸ hs'))
  rw [show (minorDetMatrix k t.toMatrix).det = M.det from rfl,
    Matrix.twoBlockTriangular_det' M p hzero_21]
  have h22 : M.toBlock (¬ p ·) (¬ p ·) = 1 := Matrix.ext fun s' s => by
    rw [Matrix.toBlock_apply, hM_eq, transvection_col_not_p t s.val s.property,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  have h11 : M.toBlock p p = 1 := Matrix.ext fun s' s => by
    rw [Matrix.toBlock_apply, hM_eq]
    let e := Set.powersetCard.ofFinEmbEquiv.symm s.val
    obtain ⟨rj, hrj⟩ :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s.val t.j).mpr s.property.1
    rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
      exteriorPower.ιMulti_family]
    change ((Pi.basisFun R (Fin n)).exteriorPower k).repr (exteriorPower.ιMulti R k
      ((Matrix.toLin (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) t.toMatrix ∘
        Pi.basisFun R (Fin n)) ∘ e)) s'.val = (1 : Matrix _ _ R) s' s
    have hrep0 : ((Pi.basisFun R (Fin n)).exteriorPower k).repr (exteriorPower.ιMulti R k
        (Function.update (Pi.basisFun R (Fin n) ∘ e) rj (Pi.basisFun R (Fin n) t.i))) s'.val =
        0 := by
      rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
      refine Matrix.det_eq_zero_of_row_eq_zero rj fun col => ?_
      simp only [Matrix.of_apply, Function.update_self, Module.Basis.coord_apply,
        Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne fun heq => s'.property.2
        (heq ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s'.val _).mp ⟨col, rfl⟩)
    rw [transvection_toLin_comp t e hrj, AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul, update_basis_comp_eq e hrj, map_add, map_smul,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrep0,
      mul_zero, add_zero, ← exteriorPower.ιMulti_family, ← exteriorPower.basis_apply]
    simp only [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, Subtype.ext_iff]
  rw [h11, h22, Matrix.det_one, Matrix.det_one, mul_one]

private theorem minorDetMatrix_mul {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    minorDetMatrix k (A * B) = minorDetMatrix k A * minorDetMatrix k B := by
  let b : Module.Basis (Fin n) R (Fin n → R) := Pi.basisFun R (Fin n)
  rw [← toMatrix_exteriorPower_map b k (A * B), Matrix.toLin_mul (v₂ := b), exteriorPower.map_comp,
    LinearMap.toMatrix_comp (b.exteriorPower k) (b.exteriorPower k) (b.exteriorPower k),
    toMatrix_exteriorPower_map, toMatrix_exteriorPower_map]

private theorem minorDetMatrix_det_universal {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    let U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
      Matrix.of fun i j => MvPolynomial.X (i, j)
    (minorDetMatrix k U).det = U.det ^ (n - 1).choose (k - 1) := by
  intro U
  let F := FractionRing (MvPolynomial (Fin n × Fin n) ℤ)
  let φ : MvPolynomial (Fin n × Fin n) ℤ →+* F := algebraMap _ F
  have hF : (minorDetMatrix k (U.map φ)).det = (U.map φ).det ^ (n - 1).choose (k - 1) :=
    Matrix.diagonal_transvection_induction (fun (A : Matrix (Fin n) (Fin n) F) =>
        (minorDetMatrix k A).det = A.det ^ (n - 1).choose (k - 1)) (U.map φ)
      (fun D _ => minorDetMatrix_diagonal_det k hk D)
      (fun t => by rw [minorDetMatrix_transvection_det, t.det, one_pow])
      (fun A B hA hB => by
        rw [minorDetMatrix_mul, Matrix.det_mul, Matrix.det_mul, hA, hB, mul_pow])
  rw [minorDetMatrix_map, ← RingHom.mapMatrix_apply φ (minorDetMatrix k U),
    ← RingHom.mapMatrix_apply φ U, ← RingHom.map_det, ← RingHom.map_det, ← map_pow] at hF
  exact IsFractionRing.injective (MvPolynomial (Fin n × Fin n) ℤ) F hF

/-- **Sylvester–Franke determinant theorem** for exterior powers: for any finite free `R`-module
`M` over an arbitrary commutative ring `R`, `f : M →ₗ[R] M`, and `k ≥ 1`,
`LinearMap.det (exteriorPower.map k f) = f.det ^ (Module.finrank R M - 1).choose (k - 1)`
(and `1` when `k = 0`). -/
theorem det_exteriorPower_map {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) (f : M →ₗ[R] M) :
    LinearMap.det (exteriorPower.map k f) =
      if k = 0 then 1 else f.det ^ (Module.finrank R M - 1).choose (k - 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hmap : exteriorPower.map 0 f = LinearMap.id := LinearMap.ext fun x =>
      (exteriorPower.zeroEquiv R M).injective
        (congrArg (· x) (exteriorPower.zeroEquiv_naturality f))
    simp only [↓reduceIte, hmap, LinearMap.det_id]
  · simp only [hk, ↓reduceIte]
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Subsingleton.elim _ _
    · let b := Module.finBasis R M; let A := LinearMap.toMatrix b b f
      rw [← LinearMap.det_toMatrix (b.exteriorPower k),
        show f = Matrix.toLin b b A from (Matrix.toLin_toMatrix b b f).symm,
        toMatrix_exteriorPower_map b k A, LinearMap.det_toLin]
      let φ : MvPolynomial (Fin (Module.finrank R M) × Fin (Module.finrank R M)) ℤ →+* R :=
        MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.1 ij.2)
      let U : Matrix (Fin (Module.finrank R M)) (Fin (Module.finrank R M))
          (MvPolynomial (Fin (Module.finrank R M) × Fin (Module.finrank R M)) ℤ) :=
        Matrix.of fun i j => MvPolynomial.X (i, j)
      rw [← show U.map φ = A from by ext i j; simp [U, φ], minorDetMatrix_map,
        ← RingHom.mapMatrix_apply φ (minorDetMatrix k U), ← RingHom.map_det,
        minorDetMatrix_det_universal k (Nat.pos_of_ne_zero hk), map_pow, RingHom.map_det,
        RingHom.mapMatrix_apply]

/-- The group homomorphism `SL(M) →* SL(⋀^k M)` induced by the `k`-th exterior power on a finite
free module `M` over any commutative ring `R`. -/
def exteriorPowerSL (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) :
    SpecialLinearGroup R M →* SpecialLinearGroup R (⋀[R]^k M) where
  toFun g := ⟨exteriorPowerEquiv R k g.toLinearEquiv, Units.ext (by
    rw [LinearEquiv.coe_det, exteriorPowerEquiv_toLinearMap,
      SpecialLinearGroup.toLinearEquiv_to_linearMap, det_exteriorPower_map]
    split_ifs <;> simp [SpecialLinearGroup.det_eq_one])⟩
  map_one' := Subtype.ext (by
    change exteriorPowerEquiv R k (SpecialLinearGroup.toLinearEquiv 1) = 1
    rw [map_one]; exact exteriorPowerEquiv_refl k)
  map_mul' g₁ g₂ := Subtype.ext (LinearEquiv.toLinearMap_injective (by
    change exteriorPower.map k ((SpecialLinearGroup.toLinearEquiv (g₁ * g₂) : M ≃ₗ[R] M) : _) =
      (exteriorPower.map k (g₁.toLinearEquiv : M →ₗ[R] M)).comp
        (exteriorPower.map k (g₂.toLinearEquiv : M →ₗ[R] M))
    rw [map_mul, ← exteriorPower.map_comp]; rfl))

theorem exteriorPowerSL_toLinearEquiv {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) (g : SpecialLinearGroup R M) :
    (exteriorPowerSL R M k g).toLinearEquiv = exteriorPowerEquiv R k g.toLinearEquiv :=
  LinearEquiv.ext fun _ => rfl

theorem exteriorPowerSL_apply_ιMulti {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] (k : ℕ) (g : SpecialLinearGroup R M) (v : Fin k → M) :
    exteriorPowerSL R M k g (exteriorPower.ιMulti R k v) = exteriorPower.ιMulti R k (g ∘ v) :=
  exteriorPowerEquiv_apply_ιMulti k g.toLinearEquiv v

/-- The group homomorphism `SL(n, R) →* SL(⋀^k (Fin n → R))` over any commutative ring `R`. -/
def matrixSLToExteriorPower (R : Type u) [CommRing R] (n k : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) R →* SpecialLinearGroup R (⋀[R]^k (Fin n → R)) :=
  (exteriorPowerSL R (Fin n → R) k).comp Matrix.SpecialLinearGroup.toLin'_equiv.toMonoidHom

theorem matrixSLToExteriorPower_apply_ιMulti (n k : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) R)
    (v : Fin k → Fin n → R) :
    matrixSLToExteriorPower R n k g (exteriorPower.ιMulti R k v) =
      exteriorPower.ιMulti R k (fun i => (g : Matrix (Fin n) (Fin n) R) *ᵥ v i) := by
  rw [matrixSLToExteriorPower, MonoidHom.comp_apply, exteriorPowerSL_apply_ιMulti]; rfl

end ExteriorDeterminantAndSL

section Equivariance

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

instance instMulActionLinearEquivGrassmannian (k : ℕ) :
    MulAction (V ≃ₗ[K] V) (Grassmannian K V k) where
  smul g W := ⟨W.submodule.map (g : V →ₗ[K] V), Module.Finite.map W.submodule (g : V →ₗ[K] V),
    by rw [LinearEquiv.finrank_map_eq]; exact W.finrank_eq⟩
  one_smul W := Grassmannian.ext (Submodule.map_id W.submodule)
  mul_smul g₁ g₂ W := Grassmannian.ext (by
    change W.submodule.map ((g₁ * g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) =
      (W.submodule.map (g₂ : V →ₗ[K] V)).map (g₁ : V →ₗ[K] V)
    rw [← Submodule.map_comp]; rfl)

@[simp]
theorem submodule_smul_linearEquiv {k : ℕ} (g : V ≃ₗ[K] V) (W : Grassmannian K V k) :
    (g • W).submodule = W.submodule.map (g : V →ₗ[K] V) := by
  change ((instMulActionLinearEquivGrassmannian k).toSMul.smul g W).submodule = _
  unfold instMulActionLinearEquivGrassmannian; rfl

instance instMulActionSLGrassmannian (k : ℕ) :
    MulAction (SpecialLinearGroup K V) (Grassmannian K V k) :=
  MulAction.compHom (Grassmannian K V k) SpecialLinearGroup.toLinearEquiv

instance instMulActionMatrixSLGrassmannian (n k : ℕ) :
    MulAction (Matrix.SpecialLinearGroup (Fin n) K) (Grassmannian K (Fin n → K) k) :=
  MulAction.compHom (Grassmannian K (Fin n → K) k)
    (SpecialLinearGroup.toLinearEquiv.comp Matrix.SpecialLinearGroup.toLin'_equiv.toMonoidHom)

/-- Equivariance of the Plücker embedding under linear automorphisms `V ≃ₗ[K] V`. -/
theorem pluckerEmbed_smul_linearEquiv {k : ℕ} (g : V ≃ₗ[K] V) (W : Grassmannian K V k) :
    pluckerEmbed K V k (g • W) =
      Projectivization.map (exteriorPowerEquiv K k g).toLinearMap
        (exteriorPowerEquiv K k g).injective (pluckerEmbed K V k W) := by
  let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
  let bg := b.map ((g.submoduleMap W.submodule).trans
    (LinearEquiv.ofEq _ _ (submodule_smul_linearEquiv g W).symm))
  rw [pluckerEmbed_eq_mk_basis W b (ιMulti_subtype_basis_ne_zero W b),
    pluckerEmbed_eq_mk_basis (g • W) bg (ιMulti_subtype_basis_ne_zero (g • W) bg),
    Projectivization.map_mk]
  congr 1
  rw [show (g • W).submodule.subtype ∘ bg = g ∘ (W.submodule.subtype ∘ b) from rfl,
    exteriorPowerEquiv_toLinearMap, exteriorPower.map_apply_ιMulti]; rfl

/-- `SL(V)`-equivariance of the Plücker embedding
`pluckerEmbed (g • W) = ⋀^k g • pluckerEmbed W`. -/
theorem pluckerEmbed_smul_SL [Module.Finite K V] {k : ℕ} (g : SpecialLinearGroup K V)
    (W : Grassmannian K V k) :
    pluckerEmbed K V k (g • W) = exteriorPowerSL K V k g • pluckerEmbed K V k W := by
  rw [Projectivization.specialLinearGroup_smul_def]
  change pluckerEmbed K V k (g.toLinearEquiv • W) =
    Projectivization.map (exteriorPowerSL K V k g).toLinearEquiv.toLinearMap _ _
  simp only [exteriorPowerSL_toLinearEquiv]; exact pluckerEmbed_smul_linearEquiv g.toLinearEquiv W

/-- `SL_n(K)`-equivariance of the Plücker embedding on `Fin n → K`. -/
theorem pluckerEmbed_smul_matrixSL {n k : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) K)
    (W : Grassmannian K (Fin n → K) k) :
    pluckerEmbed K (Fin n → K) k (g • W) =
      matrixSLToExteriorPower K n k g • pluckerEmbed K (Fin n → K) k W := by
  change pluckerEmbed K (Fin n → K) k (Matrix.SpecialLinearGroup.toLin'_equiv g • W) =
    exteriorPowerSL K (Fin n → K) k (Matrix.SpecialLinearGroup.toLin'_equiv g) •
      pluckerEmbed K (Fin n → K) k W
  exact pluckerEmbed_smul_SL (Matrix.SpecialLinearGroup.toLin'_equiv g) W

end Equivariance

/-! ### 4. Interior product contraction, Cartan's criterion, and quadratic Plücker relations -/

section Contraction

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Two `R`-linear maps out of `⋀[R]^k M` coincide if they agree on all pure wedges
`exteriorPower.ιMulti R k v`. -/
theorem exteriorPower_linearMap_ext {N : Type*} [AddCommGroup N] [Module R N] {k : ℕ}
    {φ ψ : ⋀[R]^k M →ₗ[R] N}
    (h : ∀ v : Fin k → M, φ (exteriorPower.ιMulti R k v) = ψ (exteriorPower.ιMulti R k v)) :
    φ = ψ := by ext v; exact h v

private theorem ιMulti_mul_ι_eq_snoc {N : Type*} [AddCommGroup N] [Module R N]
    (r : ℕ) (f : Fin r → N) (g : N) :
    ExteriorAlgebra.ιMulti R r f * ExteriorAlgebra.ι R g =
      ExteriorAlgebra.ιMulti R (r + 1) (Fin.snoc f g) := by
  induction r with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, one_mul, ExteriorAlgebra.ιMulti_succ_apply]
    simp [Fin.snoc]
  | succ r ih =>
    have htail : Fin.snoc (Matrix.vecTail f) g = Matrix.vecTail (Fin.snoc f g) := by
      ext i; induction i using Fin.lastCases with
      | last => simp [Matrix.vecTail, Fin.snoc_last]
      | cast j => simp [Matrix.vecTail, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail f), htail]
    conv_rhs => rw [ExteriorAlgebra.ιMulti_succ_apply,
      show Fin.snoc (α := fun _ => N) f g 0 = f 0 from by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]]

private theorem wedge_ιMulti_oneEquiv_symm {r : ℕ} (f : Fin r → Module.Dual R M)
    (g : Module.Dual R M) :
    exteriorPower.wedge R (Module.Dual R M) r 1 (exteriorPower.ιMulti R r f)
        ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g) =
      exteriorPower.ιMulti R (r + 1) (Fin.snoc f g) := by
  apply Subtype.ext; rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, oneEquiv_symm_coe,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, ιMulti_mul_ι_eq_snoc]

private def contractFun (r : ℕ) (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) : M :=
  ∑ t : Fin (r + 1), ((-1 : R) ^ (r + t.val) *
    (Matrix.of fun i j : Fin r => f j (v (t.succAbove i))).det) • v t

private theorem contractMinor_update_eq {r : ℕ} [DecidableEq (Fin (r + 1))]
    (f : Fin r → Module.Dual R M)
    (v : Fin (r + 1) → M) {t k : Fin (r + 1)} (htk : t ≠ k) (z : M) :
    let j₀ := (Fin.exists_succAbove_eq htk.symm).choose
    (Matrix.of fun i j : Fin r => f j (Function.update v k z (t.succAbove i))) =
      (Matrix.of fun i j : Fin r => f j (v (t.succAbove i))).updateRow j₀ fun j => f j z := by
  intro j₀
  have hj₀ : t.succAbove j₀ = k := (Fin.exists_succAbove_eq htk.symm).choose_spec
  ext i j
  simp only [Matrix.of_apply]
  by_cases hi : i = j₀
  · rw [hi, Matrix.updateRow_self, hj₀, Function.update_self]
  · rw [Matrix.updateRow_apply, ite_eq_right_iff.mpr (False.elim ∘ hi),
      Function.update_of_ne (fun h => hi (t.succAbove_right_injective (h.trans hj₀.symm)))]
    rfl

private theorem contractMinor_update_self_det {r : ℕ} [DecidableEq (Fin (r + 1))]
    (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) (t : Fin (r + 1)) (z : M) :
    (Matrix.of fun i j : Fin r => f j (Function.update v t z (t.succAbove i))).det =
      (Matrix.of fun i j : Fin r => f j (v (t.succAbove i))).det :=
  congrArg Matrix.det (by ext i j; simp)

private theorem contractAltInner_add {r : ℕ} [DecidableEq (Fin (r + 1))]
    (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) (k : Fin (r + 1)) (x y : M) :
    contractFun r f (Function.update v k (x + y)) =
      contractFun r f (Function.update v k x) + contractFun r f (Function.update v k y) := by
  simp only [contractFun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases htk : t = k
  · subst htk; simp only [Function.update_self, contractMinor_update_self_det, smul_add]
  · simp only [Function.update_of_ne htk]
    rw [contractMinor_update_eq f v htk (x + y), contractMinor_update_eq f v htk x,
      contractMinor_update_eq f v htk y,
      show (fun j : Fin r => f j (x + y)) = (fun j => f j x) + (fun j => f j y) from
        funext fun j => map_add (f j) x y, Matrix.det_updateRow_add, mul_add, add_smul]

private theorem contractAltInner_smul {r : ℕ} [DecidableEq (Fin (r + 1))]
    (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) (k : Fin (r + 1)) (c : R) (x : M) :
    contractFun r f (Function.update v k (c • x)) =
      c • contractFun r f (Function.update v k x) := by
  simp only [contractFun, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases htk : t = k
  · subst htk; simp only [Function.update_self, contractMinor_update_self_det, smul_comm c]
  · simp only [Function.update_of_ne htk]
    rw [contractMinor_update_eq f v htk (c • x), contractMinor_update_eq f v htk x,
      show (fun j : Fin r => f j (c • x)) = c • (fun j => f j x) from
        funext fun j => map_smul (f j) c x,
      Matrix.det_updateRow_smul, smul_smul]; congr 1; ring

private theorem contractAltInner_eq_zero {r : ℕ} (f : Fin r → Module.Dual R M)
    (v : Fin (r + 1) → M) {a b : Fin (r + 1)} (hv : v a = v b) (hab : a ≠ b) :
    contractFun r f v = 0 := by
  classical
  let Mmat : Fin (r + 1) → Matrix (Fin r) (Fin r) R := fun t =>
    Matrix.of fun i j => f j (v (t.succAbove i))
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) R := Matrix.of fun i =>
    Fin.snoc (fun j => f j (v i)) (if i = a ∨ i = b then 1 else 0)
  have hdet0 : A.det = 0 := Matrix.det_zero_of_row_eq hab (by
    ext j; induction j using Fin.lastCases <;> simp [A, Fin.snoc_castSucc, hv])
  rw [Matrix.det_succ_column A (Fin.last r)] at hdet0
  have hsub (t : Fin (r + 1)) : A.submatrix t.succAbove (Fin.last r).succAbove = Mmat t := by
    ext i j; rw [Matrix.submatrix_apply, Fin.succAbove_last]
    simp [A, Mmat, Fin.snoc_castSucc]
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, (-1 : R) ^ (x.val + r) * A x (Fin.last r) *
      (A.submatrix x.succAbove (Fin.last r).succAbove).det = 0 :=
    Finset.sum_eq_zero fun x hx => by
      simp [A, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  have hother : ∑ t ∈ (Finset.univ.erase a).erase b,
      ((-1 : R) ^ (r + t.val) * (Mmat t).det) • v t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      obtain ⟨ja, hja⟩ :=
        Fin.exists_succAbove_eq (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1.symm
      obtain ⟨jb, hjb⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp ht).1.symm
      rw [Matrix.det_zero_of_row_eq (i := ja) (j := jb) (fun h => hab (by rw [← hja, h, hjb]))
        (by ext j; dsimp only [Mmat, Matrix.of_apply]; rw [hja, hjb, hv]), mul_zero, zero_smul]
  have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem,
    Fin.val_last, hrest, add_zero, hsub, hsub] at hdet0
  have hval : A a (Fin.last r) = 1 ∧ A b (Fin.last r) = 1 := by simp [A]
  simp only [hval, mul_one] at hdet0
  rw [Nat.add_comm a.val r, Nat.add_comm b.val r] at hdet0
  change ∑ t : Fin (r + 1), ((-1 : R) ^ (r + t.val) * (Mmat t).det) • v t = 0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem,
    hother, add_zero, hv, ← add_smul, hdet0, zero_smul]

private def contractAltInner (r : ℕ) (f : Fin r → Module.Dual R M) :
    M [⋀^Fin (r + 1)]→ₗ[R] M where
  toFun := contractFun r f
  map_update_add' := contractAltInner_add f
  map_update_smul' := contractAltInner_smul f
  map_eq_zero_of_eq' := contractAltInner_eq_zero f

private theorem contractAltOuter_det_update {r : ℕ}
    (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) (k : Fin r) (t : Fin (r + 1))
    (h : Module.Dual R M) :
    (Matrix.of fun i j : Fin r => Function.update f k h j (v (t.succAbove i))).det =
      ((Matrix.of fun i j : Fin r => f j (v (t.succAbove i))).transpose.updateRow k
        fun i => h (v (t.succAbove i))).det := by
  rw [← Matrix.det_transpose]; congr 1; ext j i; by_cases hj : j = k <;> simp [hj]

private theorem contractAltOuter_add {r : ℕ} [DecidableEq (Fin r)]
    (f : Fin r → Module.Dual R M) (k : Fin r) (g₁ g₂ : Module.Dual R M) :
    exteriorPower.alternatingMapLinearEquiv (contractAltInner r (Function.update f k (g₁ + g₂))) =
      exteriorPower.alternatingMapLinearEquiv (contractAltInner r (Function.update f k g₁)) +
        exteriorPower.alternatingMapLinearEquiv (contractAltInner r (Function.update f k g₂)) := by
  have hinst : ‹DecidableEq (Fin r)› = instDecidableEqFin r := Subsingleton.elim _ _
  rw [hinst]
  refine exteriorPower_linearMap_ext fun v => ?_
  simp only [LinearMap.add_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    contractAltInner, AlternatingMap.coe_mk, MultilinearMap.coe_mk, contractFun,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [contractAltOuter_det_update f v k t (g₁ + g₂), contractAltOuter_det_update f v k t g₁,
    contractAltOuter_det_update f v k t g₂, ← hinst,
    show (fun i : Fin r => (g₁ + g₂) (v (t.succAbove i))) =
      (fun i => g₁ (v (t.succAbove i))) + (fun i => g₂ (v (t.succAbove i))) from rfl,
    Matrix.det_updateRow_add, mul_add, add_smul]

private theorem contractAltOuter_smul {r : ℕ} [DecidableEq (Fin r)]
    (f : Fin r → Module.Dual R M) (k : Fin r) (c : R) (g : Module.Dual R M) :
    exteriorPower.alternatingMapLinearEquiv (contractAltInner r (Function.update f k (c • g))) =
      c • exteriorPower.alternatingMapLinearEquiv (contractAltInner r (Function.update f k g)) := by
  have hinst : ‹DecidableEq (Fin r)› = instDecidableEqFin r := Subsingleton.elim _ _
  rw [hinst]
  refine exteriorPower_linearMap_ext fun v => ?_
  simp only [LinearMap.smul_apply, contractAltInner, AlternatingMap.coe_mk,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, MultilinearMap.coe_mk, contractFun,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [contractAltOuter_det_update f v k t (c • g), contractAltOuter_det_update f v k t g, ← hinst,
    show (fun i : Fin r => (c • g) (v (t.succAbove i))) =
      c • (fun i => g (v (t.succAbove i))) from rfl,
    Matrix.det_updateRow_smul, smul_smul]; congr 1; ring

private def contractAltOuter (r : ℕ) :
    (Module.Dual R M) [⋀^Fin r]→ₗ[R] (⋀[R]^(r + 1) M →ₗ[R] M) where
  toFun f := exteriorPower.alternatingMapLinearEquiv (contractAltInner r f)
  map_update_add' := contractAltOuter_add
  map_update_smul' := contractAltOuter_smul
  map_eq_zero_of_eq' := fun f {a b} hfab hab => exteriorPower_linearMap_ext fun v => by
    simp only [LinearMap.zero_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      contractAltInner, AlternatingMap.coe_mk, MultilinearMap.coe_mk, contractFun]
    exact Finset.sum_eq_zero fun t _ => by
      rw [Matrix.det_zero_of_column_eq hab (fun i => by dsimp; rw [hfab]), mul_zero, zero_smul]

/-- Vector-valued exterior contraction `α ⌟ ω ∈ M` for `α : ⋀[R]^r (Module.Dual R M)` and
`ω : ⋀[R]^(r + 1) M`. -/
def contractVec (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (r : ℕ) : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] M :=
  exteriorPower.alternatingMapLinearEquiv (contractAltOuter r)

@[simp]
theorem contractVec_ιMulti_ιMulti {r : ℕ} (f : Fin r → Module.Dual R M) (v : Fin (r + 1) → M) :
    contractVec R M r (exteriorPower.ιMulti R r f) (exteriorPower.ιMulti R (r + 1) v) =
      ∑ t : Fin (r + 1), ((-1 : R) ^ (r + t.val) *
        (Matrix.of fun i j : Fin r => f j (v (t.succAbove i))).det) • v t := by
  simp [contractVec, contractAltOuter, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    contractAltInner, contractFun]

theorem contractVec_zero_deg (v : M) :
    contractVec R M 0 (exteriorPower.ιMulti R 0 Fin.elim0)
      (exteriorPower.ιMulti R 1 fun _ => v) = v := by
  rw [contractVec_ιMulti_ιMulti, Fin.sum_univ_one]
  simp

/-- Pairing `contractVec α ω` with `g : Module.Dual R M` equals `exteriorPower.pairingDual` of
`α ∧ g` with `ω`. -/
theorem dual_contractVec_eq_pairingDual {r : ℕ} (g : Module.Dual R M)
    (α : ⋀[R]^r (Module.Dual R M)) (ω : ⋀[R]^(r + 1) M) :
    g (contractVec R M r α ω) =
      exteriorPower.pairingDual R M (r + 1)
        (exteriorPower.wedge R (Module.Dual R M) r 1 α
          ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g)) ω := by
  let L₁ := LinearMap.llcomp R (⋀[R]^(r + 1) M) M R g ∘ₗ contractVec R M r
  let L₂ := (exteriorPower.pairingDual R M (r + 1)).comp
    ((exteriorPower.wedge R (Module.Dual R M) r 1).flip
      ((exteriorPower.oneEquiv R (Module.Dual R M)).symm g))
  change L₁ α ω = L₂ α ω
  refine congrArg (fun φ : ⋀[R]^r (Module.Dual R M) →ₗ[R] ⋀[R]^(r + 1) M →ₗ[R] R => φ α ω)
    (exteriorPower_linearMap_ext fun f => exteriorPower_linearMap_ext fun v => ?_)
  dsimp [L₁, L₂]
  rw [contractVec_ιMulti_ιMulti, map_sum, wedge_ιMulti_oneEquiv_symm,
    exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_succ_column
      (Matrix.of fun i j => (Fin.snoc (α := fun _ => Module.Dual R M) f g j) (v i)) (Fin.last r)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show (Matrix.of fun i j => (Fin.snoc (α := fun _ => Module.Dual R M) f g j) (v i)).submatrix
      t.succAbove (Fin.last r).succAbove = Matrix.of fun i j => f j (v (t.succAbove i)) from by
    ext i j; simp [Fin.succAbove_last, Fin.snoc_castSucc]]
  simp only [map_smul, smul_eq_mul, Matrix.of_apply, Fin.snoc_last, Fin.val_last]; ring

/-- Cofactor expansion of `pairingDual` against `wedgeLeft R M k v ω`. -/
theorem pairingDual_ιMulti_wedgeLeft {k : ℕ} (g : Fin (k + 1) → Module.Dual R M) (v : M)
    (ω : ⋀[R]^k M) :
    exteriorPower.pairingDual R M (k + 1) (exteriorPower.ιMulti R (k + 1) g)
        (wedgeLeft R M k v ω) =
      ∑ t : Fin (k + 1), (-1 : R) ^ t.val * g t v *
        exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove)) ω := by
  let L₁ := (exteriorPower.pairingDual R M (k + 1) (exteriorPower.ιMulti R (k + 1) g)).comp
    (wedgeLeft R M k v)
  let L₂ : ⋀[R]^k M →ₗ[R] R := ∑ t : Fin (k + 1), ((-1 : R) ^ t.val * g t v) •
    exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove))
  rw [show exteriorPower.pairingDual R M (k + 1) (exteriorPower.ιMulti R (k + 1) g)
      (wedgeLeft R M k v ω) = L₁ ω from rfl,
    show (∑ t : Fin (k + 1), (-1 : R) ^ t.val * g t v *
      exteriorPower.pairingDual R M k (exteriorPower.ιMulti R k (g ∘ t.succAbove)) ω) = L₂ ω by
        simp [L₂, LinearMap.sum_apply, mul_assoc]]
  refine congrArg (fun φ : ⋀[R]^k M →ₗ[R] R => φ ω) (exteriorPower_linearMap_ext fun w => ?_)
  dsimp [L₁, L₂]
  rw [wedgeLeft_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti,
    Matrix.det_succ_row_zero, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun t _ => by
    simp only [LinearMap.smul_apply, smul_eq_mul, Matrix.of_apply,
      Fin.cons_zero, exteriorPower.pairingDual_ιMulti_ιMulti]; rfl

private theorem pairingDual_ιMulti_eq_ιMultiDual {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι R M) {k : ℕ} (s : Set.powersetCard ι k) (ω : ⋀[R]^k M) :
    exteriorPower.pairingDual R M k
        (exteriorPower.ιMulti R k (b.coord ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) ω =
      (b.exteriorPower k).repr ω s := by
  rw [exteriorPower.basis_repr_apply]
  refine congrArg (fun φ : ⋀[R]^k M →ₗ[R] R => φ ω) (exteriorPower_linearMap_ext fun w => ?_)
  rw [exteriorPower.pairingDual_ιMulti_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

/-- Alternating coordinate evaluation of `ω : ⋀[R]^k V` against any tuple `f : Fin k → Fin n` via
`pairingDual` coincides with `plueckerAltEval (pluckerCoords b k ω) f`. -/
theorem pairingDual_coord_eq_plueckerAltEval {V : Type v} [AddCommGroup V] [Module R V] {n k : ℕ}
    (b : Module.Basis (Fin n) R V) (f : Fin k → Fin n) (ω : ⋀[R]^k V) :
    exteriorPower.pairingDual R V k (exteriorPower.ιMulti R k (b.coord ∘ f)) ω =
      plueckerAltEval (pluckerCoords b k ω) f := by
  by_cases hinj : Function.Injective f
  · let s := Finset.univ.image f
    have hcard : s.card = k := (Finset.card_image_of_injective _ hinj).trans (Finset.card_fin k)
    let e := s.orderEmbOfFin hcard
    let I : PlueckerIdx n k := ⟨e, fun _ _ hlt => e.strictMono hlt⟩
    have himg : Finset.univ.image e = s := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ => Finset.orderEmbOfFin_mem s hcard i)
      (by rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin, hcard])
    let ef : Fin k ≃ s := Equiv.ofBijective
      (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, hy⟩ =>
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hy; ⟨i, Subtype.ext hi⟩⟩
    let ee : Fin k ≃ s := Equiv.ofBijective (fun i => ⟨e i, Finset.orderEmbOfFin_mem s hcard i⟩)
      ⟨fun _ _ h => e.injective (congrArg Subtype.val h), fun ⟨_, hy⟩ =>
        let ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ hy); ⟨i, Subtype.ext hi⟩⟩
    have hcomp_f : f = I.val ∘ (ef.trans ee.symm) := funext fun i =>
      (congrArg Subtype.val (ee.apply_symm_apply (ef i))).symm
    rw [show b.coord ∘ f = (b.coord ∘ I.val) ∘ (ef.trans ee.symm) by rw [hcomp_f]; rfl,
      (exteriorPower.ιMulti R k).map_perm, Units.smul_def, map_zsmul, LinearMap.smul_apply,
      ← ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard I,
      pairingDual_ιMulti_eq_ιMultiDual b (pluckerIdxEquivPowersetCard n k I),
      ← pluckerCoords_apply, hcomp_f, plueckerAltEval_comp_perm, plueckerAltEval_sorted,
      zsmul_eq_mul]
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      by_contra h; exact hinj fun a b hab => by_contra fun hne => h ⟨a, b, hab, hne⟩
    rw [(exteriorPower.ιMulti R k).map_eq_zero_of_eq (b.coord ∘ f)
      (by simp [Function.comp_apply, hij]) hne, map_zero, LinearMap.zero_apply,
      plueckerAltEval_of_not_injective _ hinj]

/-- Coordinates of `(α ⌟ ω) ∧ ω` in `⋀[R]^(r + 2) V` are explicit quadratic Sylvester–Plücker
expressions in `pluckerCoords b (r + 1) ω`. -/
theorem pluckerCoords_wedgeLeft_contractVec {V : Type v} [AddCommGroup V] [Module R V] {n r : ℕ}
    (b : Module.Basis (Fin n) R V) (α : Fin r → Fin n) (β : Fin (r + 2) → Fin n)
    (ω : ⋀[R]^(r + 1) V) :
    exteriorPower.pairingDual R V (r + 2) (exteriorPower.ιMulti R (r + 2) (b.coord ∘ β))
        (wedgeLeft R V (r + 1)
          (contractVec R V r (exteriorPower.ιMulti R r (b.coord ∘ α)) ω) ω) =
      ∑ t : Fin (r + 2), (-1 : R) ^ t.val *
        plueckerAltEval (pluckerCoords b (r + 1) ω) (Fin.snoc α (β t)) *
        plueckerAltEval (pluckerCoords b (r + 1) ω) (β ∘ t.succAbove) := by
  rw [pairingDual_ιMulti_wedgeLeft]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dual_contractVec_eq_pairingDual, wedge_ιMulti_oneEquiv_symm,
    show Fin.snoc (b.coord ∘ α) ((b.coord ∘ β) t) = b.coord ∘ Fin.snoc α (β t) from by
      ext i; exact Fin.lastCases (by simp) (fun _ => by simp) i]
  rw [Function.comp_assoc b.coord β t.succAbove, pairingDual_coord_eq_plueckerAltEval,
    pairingDual_coord_eq_plueckerAltEval]

/-- Coordinate-free contraction Plücker relations `(α ⌟ ω) ∧ ω = 0` hold for all `α : ⋀[R]^r V*`
if and only if `pluckerCoords b (r + 1) ω` satisfies `SatisfiesSylvesterPluecker`, over any
commutative ring `R`. -/
theorem contractVec_wedge_eq_zero_iff_sylvesterPluecker {V : Type v} [AddCommGroup V] [Module R V]
    {n r : ℕ} (b : Module.Basis (Fin n) R V) (ω : ⋀[R]^(r + 1) V) :
    (∀ α : ⋀[R]^r (Module.Dual R V), wedgeLeft R V (r + 1) (contractVec R V r α ω) ω = 0) ↔
      SatisfiesSylvesterPluecker (pluckerCoords b (r + 1) ω) := by
  refine ⟨fun h r' hk α β => ?_, fun h α => ?_⟩
  · obtain rfl : r = r' := Nat.succ.inj hk
    dsimp only [SatisfiesSylvesterPluecker]
    rw [← pluckerCoords_wedgeLeft_contractVec b α β ω,
      h (exteriorPower.ιMulti R r (b.coord ∘ α)), map_zero]
  have hbas (s : Set.powersetCard (Fin n) r) :
      wedgeLeft R V (r + 1) (contractVec R V r ((b.dualBasis.exteriorPower r) s) ω) ω = 0 := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      show (b.dualBasis : Fin n → Module.Dual R V) = b.coord from funext fun _ => b.ext (by simp)]
    refine pluckerCoords_injective b (r + 2) (funext fun J => ?_)
    rw [map_zero, Pi.zero_apply, pluckerCoords_apply, ← pairingDual_ιMulti_eq_ιMultiDual,
      ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard J, pluckerCoords_wedgeLeft_contractVec]
    exact h r rfl (Set.powersetCard.ofFinEmbEquiv.symm s) J.val
  rw [← (b.dualBasis.exteriorPower r).sum_repr α, map_sum, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun s _ => by
    rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hbas s, smul_zero]

end Contraction

/-! ### 5. Decomposable `k`-vectors, Cartan's criterion, and the Klein quadric -/

section DecomposabilityAndKlein

/-- A `k`-vector `ω : ⋀[R]^k M` is **decomposable** (pure) if `ω = c • ιMulti R k v` for some
scalar `c : R` and `k`-tuple `v : Fin k → M`. -/
def IsDecomposable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (ω : ⋀[R]^k M) : Prop :=
  ∃ (c : R) (v : Fin k → M), ω = c • exteriorPower.ιMulti R k v

section GeneralDecomposable

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

theorem isDecomposable_zero_vec (k : ℕ) : IsDecomposable R M k (0 : ⋀[R]^k M) :=
  ⟨0, fun _ => 0, (zero_smul R _).symm⟩

theorem isDecomposable_ιMulti (k : ℕ) (v : Fin k → M) :
    IsDecomposable R M k (exteriorPower.ιMulti R k v) :=
  ⟨1, v, (one_smul R _).symm⟩

theorem isDecomposable_smul {k : ℕ} (a : R) {ω : ⋀[R]^k M} (h : IsDecomposable R M k ω) :
    IsDecomposable R M k (a • ω) := by
  obtain ⟨c, v, rfl⟩ := h
  exact ⟨a * c, v, smul_smul a c _⟩

/-- For `k > 0`, decomposability is equivalent to `ω = ιMulti R k v` (no outer scalar needed). -/
theorem isDecomposable_iff_exists_ιMulti_of_pos {k : ℕ} (hk : 0 < k) (ω : ⋀[R]^k M) :
    IsDecomposable R M k ω ↔ ∃ v : Fin k → M, ω = exteriorPower.ιMulti R k v := by
  constructor
  · rintro ⟨c, v, rfl⟩
    refine ⟨Function.update v ⟨0, hk⟩ (c • v ⟨0, hk⟩), ?_⟩
    rw [AlternatingMap.map_update_smul, Function.update_eq_self]
  · rintro ⟨v, rfl⟩
    exact isDecomposable_ιMulti k v

theorem isDecomposable_zero_deg (ω : ⋀[R]^0 M) : IsDecomposable R M 0 ω :=
  ⟨exteriorPower.zeroEquiv R M ω, Fin.elim0, (exteriorPower.zeroEquiv R M).injective (by
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one])⟩

theorem isDecomposable_one_deg (ω : ⋀[R]^1 M) : IsDecomposable R M 1 ω :=
  ⟨1, fun _ => exteriorPower.oneEquiv R M ω, by
    rw [one_smul]
    exact (exteriorPower.oneEquiv R M).injective (by simp [exteriorPower.oneEquiv_ιMulti])⟩

private theorem contractVec_ιMulti_mem_span (r : ℕ) (f : Fin r → Module.Dual R M)
    (v : Fin (r + 1) → M) :
    contractVec R M r (exteriorPower.ιMulti R r f) (exteriorPower.ιMulti R (r + 1) v) ∈
      Submodule.span R (Set.range v) := by
  rw [contractVec_ιMulti_ιMulti]
  exact Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))

private theorem wedgeLeft_ιMulti_eq_zero_of_mem_span {k : ℕ} {v : Fin k → M} {u : M}
    (hu : u ∈ Submodule.span R (Set.range v)) :
    wedgeLeft R M k u (exteriorPower.ιMulti R k v) = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [map_add, ha, hb])
    (fun c a _ ha => by simp [map_smul, ha]) hu
  rintro _ ⟨i, rfl⟩
  rw [wedgeLeft_apply_ιMulti]
  exact (exteriorPower.ιMulti R (k + 1)).map_eq_zero_of_eq _
    (by simp : Fin.cons (α := fun _ => M) (v i) v 0 = Fin.cons (α := fun _ => M) (v i) v i.succ)
    (Fin.succ_ne_zero i).symm

/-- Every decomposable `(r + 1)`-vector satisfies the contraction Plücker relations over any
commutative ring `R`. -/
theorem wedgeLeft_contractVec_eq_zero_of_isDecomposable {r : ℕ} {ω : ⋀[R]^(r + 1) M}
    (hω : IsDecomposable R M (r + 1) ω) (α : ⋀[R]^r (Module.Dual R M)) :
    wedgeLeft R M (r + 1) (contractVec R M r α ω) ω = 0 := by
  obtain ⟨c, v, rfl⟩ := hω
  let φ : ⋀[R]^r (Module.Dual R M) →ₗ[R] (M ⧸ Submodule.span R (Set.range v)) :=
    (Submodule.span R (Set.range v)).mkQ.comp
      ((contractVec R M r).flip (exteriorPower.ιMulti R (r + 1) v))
  have hmem : contractVec R M r α (exteriorPower.ιMulti R (r + 1) v) ∈
      Submodule.span R (Set.range v) := (Submodule.Quotient.mk_eq_zero _).mp (congrArg (· α)
    (exteriorPower_linearMap_ext fun f =>
      (Submodule.Quotient.mk_eq_zero _).mpr (contractVec_ιMulti_mem_span r f v) : φ = 0))
  simp only [map_smul, LinearMap.smul_apply, wedgeLeft_ιMulti_eq_zero_of_mem_span hmem,
    smul_zero]

end GeneralDecomposable

section FieldDecomposable

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem linearIndependent_of_ιMulti_ne_zero {k : ℕ} {v : Fin k → V}
    (hne : exteriorPower.ιMulti K k v ≠ 0) : LinearIndependent K v := by
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨c, hc0, j, hcj⟩ := hdep
  have hvj : v j = ∑ i ∈ Finset.univ.erase j, (-(c j)⁻¹ * c i) • v i := by
    have hneg := eq_neg_of_add_eq_zero_left
      (by rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hc0)
    rw [← one_smul K (v j), ← inv_mul_cancel₀ hcj, mul_smul, hneg, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, neg_mul, neg_smul]
  apply hne; rw [← Function.update_eq_self j v, hvj, AlternatingMap.map_update_sum]
  exact Finset.sum_eq_zero fun i hi => by
    rw [AlternatingMap.map_update_smul, (exteriorPower.ιMulti K k).map_eq_zero_of_eq _
      (by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      (Finset.ne_of_mem_erase hi).symm, smul_zero]

private def spanGrassmannian {k : ℕ} {v : Fin k → V} (hli : LinearIndependent K v) :
    Grassmannian K V k :=
  ⟨Submodule.span K (Set.range v), Module.Finite.span_of_finite K (Set.finite_range v),
    (finrank_span_eq_card hli).trans (Fintype.card_fin k)⟩

private theorem annihilatorSubmodule_iotaMulti_eq_span {k : ℕ} {v : Fin k → V}
    (hne : exteriorPower.ιMulti K k v ≠ 0) :
    let hli := linearIndependent_of_ιMulti_ne_zero hne
    annihilatorSubmodule K V k (exteriorPower.ιMulti K k v) = (spanGrassmannian hli).submodule ∧
      Module.finrank K (spanGrassmannian hli).submodule = k := by
  intro hli
  have hmk := Projectivization.mk_rep (pluckerEmbed K V k (spanGrassmannian hli))
  rw [pluckerEmbed_eq_mk_span _ hli rfl hne, Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨a, ha⟩ := hmk
  have hrep := annihilatorSubmodule_rep_pluckerEmbed (spanGrassmannian hli)
  rw [pluckerEmbed_eq_mk_span _ hli rfl hne, ← ha, Units.smul_def,
    annihilatorSubmodule_smul a.ne_zero] at hrep
  exact ⟨hrep, (spanGrassmannian hli).finrank_eq⟩

/-- Nonzero decomposable `k`-vectors are precisely representatives of the Plücker image
`Set.range (pluckerEmbed K V k)`. -/
theorem isDecomposable_iff_mem_range_pluckerEmbed {k : ℕ} {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    IsDecomposable K V k ω ↔ Projectivization.mk K ω hω ∈ Set.range (pluckerEmbed K V k) := by
  constructor
  · rintro ⟨c, v, rfl⟩
    have hc : c ≠ 0 := fun h => hω (by simp [h])
    have hne : exteriorPower.ιMulti K k v ≠ 0 := fun h => hω (by simp [h])
    have hli := linearIndependent_of_ιMulti_ne_zero hne
    refine ⟨spanGrassmannian hli, ?_⟩
    rw [pluckerEmbed_eq_mk_span _ hli rfl hne, Projectivization.mk_eq_mk_iff']
    exact ⟨(Units.mk0 c hc)⁻¹, by simp [smul_smul, inv_mul_cancel₀ hc]⟩
  · rintro ⟨W, hW⟩
    let b := Module.finBasisOfFinrankEq K W.submodule W.finrank_eq
    rw [pluckerEmbed_eq_mk_basis W b (ιMulti_subtype_basis_ne_zero W b),
      Projectivization.mk_eq_mk_iff] at hW
    obtain ⟨a, ha⟩ := hW
    exact ⟨((a⁻¹ : Kˣ) : K), W.submodule.subtype ∘ b, by
      rw [← ha, Units.smul_def, smul_smul, Units.val_inv_eq_inv_val,
        inv_mul_cancel₀ a.ne_zero, one_smul]⟩

/-- For `ω ≠ 0` and an ordered basis `b : Basis (Fin n) K V`, decomposability of `ω` is equivalent
to `IsPlueckerDecomposable (pluckerCoords b k ω)`. -/
theorem isDecomposable_iff_isPlueckerDecomposable {n k : ℕ} (b : Module.Basis (Fin n) K V)
    {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    IsDecomposable K V k ω ↔ IsPlueckerDecomposable (pluckerCoords b k ω) := by
  constructor
  · rintro ⟨c, v, rfl⟩
    have hc : c ≠ 0 := fun h => hω (by simp [h])
    have hne : exteriorPower.ιMulti K k v ≠ 0 := fun h => hω (by simp [h])
    have hli := linearIndependent_of_ιMulti_ne_zero hne
    let M : Matrix (Fin k) (Fin n) K := fun i j => b.repr (v i) j
    refine ⟨c, M, hc, fun a₁ a₂ hab => ?_, by rw [map_smul, pluckerCoords_ιMulti]⟩
    have hva : ∑ i : Fin k, (a₁ - a₂) i • v i = 0 := by
      apply b.repr.injective; ext j
      simpa [M, map_sum, map_smul, Matrix.vecMul, dotProduct, sub_mul,
        Finset.sum_sub_distrib, mul_comm, sub_eq_zero] using congrFun hab j
    exact sub_eq_zero.mp (funext fun i => (Fintype.linearIndependent_iff.mp hli (a₁ - a₂) hva) i)
  · rintro ⟨c, M, hreal⟩
    let v : Fin k → V := fun i => ∑ j : Fin n, M i j • b j
    refine ⟨c, v, pluckerCoords_injective b k ?_⟩
    rw [map_smul, pluckerCoords_ιMulti, hreal.eq_smul_minorVec,
      show (fun i j => b.repr (v i) j) = M from funext fun i => funext fun j => by
        simp [v, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]]

private theorem exists_basis_inl_eq {m : ℕ} {u : Fin m → V} (hli : LinearIndependent K u) :
    ∃ (ι' : Type v) (_ : LinearOrder (Fin m ⊕ ι')) (b : Module.Basis (Fin m ⊕ ι') K V),
      ∀ i : Fin m, b (Sum.inl i) = u i := by
  classical
  let U := Submodule.span K (Set.range u)
  obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
  let b := ((Module.Basis.span hli).prod (Module.Basis.ofVectorSpace K U')).map
    (Submodule.prodEquivOfIsCompl U U' hcompl)
  refine ⟨Module.Basis.ofVectorSpaceIndex K U', IsWellOrder.linearOrder WellOrderingRel, b,
    fun i => by simp [b, Module.Basis.prod_apply, Module.Basis.span_apply]⟩

private theorem basis_exteriorPower_repr_eq_zero_of_wedgeLeft {ι : Type*} [LinearOrder ι]
    (b : Module.Basis ι K V) {k : ℕ} (ω : ⋀[K]^k V) (S : Set.powersetCard ι k) {i₀ : ι}
    (hi₀ : i₀ ∉ S.val) (hwedge : wedgeLeft K V k (b i₀) ω = 0) :
    (b.exteriorPower k).repr ω S = 0 := by
  let S' : Set.powersetCard ι (k + 1) := ⟨insert i₀ S.val, by
    change (insert i₀ S.val).card = k + 1; rw [Finset.card_insert_of_notMem hi₀, S.property]⟩
  let eS' := Set.powersetCard.ofFinEmbEquiv.symm S'
  obtain ⟨p₀, hp₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S' i₀).mpr
    (Finset.mem_insert_self i₀ S.val)
  let g : Fin k ↪o ι :=
    OrderEmbedding.ofStrictMono (eS' ∘ p₀.succAbove)
      (eS'.strictMono.comp (Fin.strictMono_succAbove p₀))
  have heS_eq : eS' ∘ p₀.succAbove = Set.powersetCard.ofFinEmbEquiv.symm S :=
    congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' (f := g) S.property fun a : Fin k =>
      (Finset.mem_insert.mp ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S' _).mp
        ⟨p₀.succAbove a, rfl⟩)).resolve_left
        (fun h => Fin.succAbove_ne p₀ a (eS'.injective (h.trans hp₀.symm))))
  have hpair := congrArg (exteriorPower.pairingDual K V (k + 1)
    (exteriorPower.ιMulti K (k + 1) (b.coord ∘ eS'))) hwedge
  rw [map_zero, pairingDual_ιMulti_wedgeLeft, Finset.sum_eq_single p₀] at hpair
  · rw [Function.comp_apply, hp₀, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one, Function.comp_assoc, heS_eq,
      pairingDual_ιMulti_eq_ιMultiDual, mul_eq_zero] at hpair
    exact hpair.resolve_left (pow_ne_zero p₀.val (neg_ne_zero.mpr one_ne_zero))
  · intro t _ hne
    have hne' : eS' t ≠ i₀ := fun h => hne (eS'.injective (h.trans hp₀.symm))
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hne'.symm]
  · exact fun hnot => absurd (Finset.mem_univ p₀) hnot

private theorem eq_zero_of_linearIndependent_mem_annihilator {k : ℕ} (ω : ⋀[K]^k V)
    {u : Fin (k + 1) → V} (hli : LinearIndependent K u)
    (hu : ∀ i : Fin (k + 1), u i ∈ annihilatorSubmodule K V k ω) : ω = 0 := by
  obtain ⟨ι', _, b, hbinl⟩ := exists_basis_inl_eq hli
  refine (b.exteriorPower k).repr.injective (Finsupp.ext fun S => ?_)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), Sum.inl i₀ ∉ S.val := by
    by_contra h; push Not at h
    have hle := Finset.card_le_card
      ((Finset.image_subset_iff (s := (Finset.univ : Finset (Fin (k + 1))))).mpr fun i _ => h i)
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin, S.prop] at hle
    exact Nat.not_succ_le_self k hle
  exact (basis_exteriorPower_repr_eq_zero_of_wedgeLeft b ω S hi₀ (by
    rw [hbinl]; exact (mem_annihilatorSubmodule_iff ω (u i₀)).mp (hu i₀))).trans (by simp)

/-- **Cartan's dimension bound**: the wedge-annihilator of any nonzero `ω : ⋀[K]^k V` is
finite-dimensional with `finrank ≤ k` (even when `V` is infinite-dimensional). -/
theorem finrank_annihilatorSubmodule_le {k : ℕ} {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    Module.Finite K (annihilatorSubmodule K V k ω) ∧
      Module.finrank K (annihilatorSubmodule K V k ω) ≤ k := by
  let W := annihilatorSubmodule K V k ω
  let BW := Module.Basis.ofVectorSpace K W
  let ιW := Module.Basis.ofVectorSpaceIndex K W
  have hno_inj : IsEmpty (Fin (k + 1) ↪ ιW) := ⟨fun emb => hω
    (eq_zero_of_linearIndependent_mem_annihilator ω
      ((BW.linearIndependent.comp emb emb.injective).map' W.subtype W.ker_subtype)
      fun i => (BW (emb i)).property)⟩
  have hfin : Finite ιW := by_contra fun hinf =>
    haveI : Infinite ιW := not_finite_iff_infinite.mp hinf
    hno_inj.false (Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩ (Infinite.natEmbedding ιW))
  let : Fintype ιW := Fintype.ofFinite ιW
  refine ⟨Module.Finite.of_basis BW, ?_⟩
  rw [Module.finrank_eq_card_basis BW]
  exact by_contra fun hgt => hno_inj.false (Function.Embedding.trans
    ⟨Fin.castLE (Nat.lt_of_not_ge hgt), Fin.castLE_injective _⟩
    (Fintype.equivFin ιW).symm.toEmbedding)

/-- **Cartan's wedge-annihilator criterion**: a nonzero `ω : ⋀[K]^k V` is decomposable if and only
if its wedge-annihilator has dimension `k`. -/
theorem isDecomposable_iff_finrank_annihilatorSubmodule {k : ℕ} {ω : ⋀[K]^k V} (hω : ω ≠ 0) :
    IsDecomposable K V k ω ↔ Module.finrank K (annihilatorSubmodule K V k ω) = k := by
  classical
  constructor
  · rintro ⟨c, v, rfl⟩
    have ⟨heq, hfin⟩ := annihilatorSubmodule_iotaMulti_eq_span (fun h => hω (by rw [h, smul_zero]))
    rw [annihilatorSubmodule_smul (fun h => hω (by rw [h, zero_smul])), heq, hfin]
  · intro hdim
    let W := annihilatorSubmodule K V k ω
    have : Module.Finite K W := (finrank_annihilatorSubmodule_le hω).left
    let bW := Module.finBasisOfFinrankEq K W hdim
    obtain ⟨ι', _, b, hbinl⟩ :=
      exists_basis_inl_eq (bW.linearIndependent.map' W.subtype W.ker_subtype)
    let S₀ : Set.powersetCard (Fin k ⊕ ι') k := ⟨Finset.univ.image Sum.inl, by
      change (Finset.univ.image Sum.inl : Finset (Fin k ⊕ ι')).card = k
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]⟩
    have hrep (S : Set.powersetCard (Fin k ⊕ ι') k) (hne : S ≠ S₀) :
        (b.exteriorPower k).repr ω S = 0 := by
      obtain ⟨x, hx0, hxS⟩ := Finset.not_subset.mp fun hsub => hne (Subtype.ext
        (Finset.eq_of_subset_of_card_le hsub (S.property.trans S₀.property.symm).le)).symm
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx0
      exact basis_exteriorPower_repr_eq_zero_of_wedgeLeft b ω S hxS
        (by rw [hbinl]; exact (mem_annihilatorSubmodule_iff ω _).mp (bW i₀).property)
    have hω_eq : ω = ((b.exteriorPower k).repr ω S₀) • b.exteriorPower k S₀ := by
      conv_lhs => rw [← (b.exteriorPower k).linearCombination_repr ω,
        Finsupp.linearCombination_apply, Finsupp.sum]
      rw [Finset.sum_eq_single S₀ (fun S _ hne => by rw [hrep S hne, zero_smul])
        (fun hnot => by rw [Finsupp.notMem_support_iff.mp hnot, zero_smul])]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family] at hω_eq
    exact ⟨(b.exteriorPower k).repr ω S₀,
      b ∘ Set.powersetCard.ofFinEmbEquiv.symm S₀, hω_eq⟩

private theorem snoc_succAbove_perm_sign {r : ℕ} (i : Fin (r + 1)) :
    ∃ σ : Equiv.Perm (Fin (r + 1)), Fin.snoc i.succAbove i = σ :=
  ⟨⟨Fin.snoc i.succAbove i, Fin.insertNth i (Fin.last r) Fin.castSucc,
    fun y => by induction y using Fin.lastCases <;>
      simp [Fin.snoc_last, Fin.insertNth_apply_same, Fin.snoc_castSucc,
        Fin.insertNth_apply_succAbove],
    fun x => by
      rcases eq_or_ne x i with rfl | hne
      · simp [Fin.insertNth_apply_same, Fin.snoc_last]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
        simp [Fin.insertNth_apply_succAbove, Fin.snoc_castSucc]⟩, rfl⟩

/-- **Contraction Plücker characterization**: an `(r + 1)`-vector `ω : ⋀[K]^(r + 1) V` is
decomposable if and only if `(α ⌟ ω) ∧ ω = 0` for all `α : ⋀[K]^r V*`, over every field `K` and
arbitrary `K`-vector space `V`. -/
theorem isDecomposable_iff_contractVec_wedge {r : ℕ} (ω : ⋀[K]^(r + 1) V) :
    IsDecomposable K V (r + 1) ω ↔
      ∀ α : ⋀[K]^r (Module.Dual K V), wedgeLeft K V (r + 1) (contractVec K V r α ω) ω = 0 := by
  refine ⟨wedgeLeft_contractVec_eq_zero_of_isDecomposable, fun h => ?_⟩
  by_cases hω : ω = 0
  · subst hω; exact isDecomposable_zero_vec (r + 1)
  · classical
    have : LinearOrder (Module.Basis.ofVectorSpaceIndex K V) :=
      IsWellOrder.linearOrder WellOrderingRel
    let b := Module.Basis.ofVectorSpace K V
    obtain ⟨S, hS⟩ : ∃ S, (b.exteriorPower (r + 1)).repr ω S ≠ 0 := by_contra fun hnone =>
      hω ((b.exteriorPower (r + 1)).repr.injective (Finsupp.ext fun S =>
        by_contra fun hne => hnone ⟨S, fun h0 => hne (by simp [h0])⟩))
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    let αf (i : Fin (r + 1)) := exteriorPower.ιMulti K r (b.coord ∘ eS ∘ i.succAbove)
    let u (i : Fin (r + 1)) := contractVec K V r (αf i) ω
    have hdiag (i j : Fin (r + 1)) (hij : i ≠ j) : b.coord (eS j) (u i) = 0 := by
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      rw [dual_contractVec_eq_pairingDual, wedge_ιMulti_oneEquiv_symm,
        (exteriorPower.ιMulti K (r + 1)).map_eq_zero_of_eq _
          (by simp [Fin.snoc_castSucc, Fin.snoc_last, ha]) (Fin.castSucc_ne_last a),
        map_zero, LinearMap.zero_apply]
    have hnz (i : Fin (r + 1)) : b.coord (eS i) (u i) ≠ 0 := by
      obtain ⟨σ, hσ⟩ := snoc_succAbove_perm_sign i
      rw [dual_contractVec_eq_pairingDual, wedge_ιMulti_oneEquiv_symm,
        show Fin.snoc (b.coord ∘ eS ∘ i.succAbove) (b.coord (eS i)) = (b.coord ∘ eS) ∘ σ from
          funext fun x => by
            rw [Function.comp_apply, Function.comp_apply, ← hσ]
            induction x using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc],
        (exteriorPower.ιMulti K (r + 1)).map_perm, Units.smul_def, map_zsmul,
        LinearMap.smul_apply, pairingDual_ιMulti_eq_ιMultiDual, zsmul_eq_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsig | hsig <;> simp [hsig, hS]
    have hli : LinearIndependent K u := Fintype.linearIndependent_iff.mpr fun c hc j => by
      have hc' := congrArg (b.coord (eS j)) hc
      rw [map_zero, map_sum, Finset.sum_eq_single j
        (fun i _ hij => by simp [map_smul, hdiag i j hij])
        (fun hnot => absurd (Finset.mem_univ j) hnot)] at hc'
      exact (mul_eq_zero.mp (by simpa [map_smul, smul_eq_mul] using hc')).resolve_right (hnz j)
    have huW : LinearIndependent K (fun i =>
        (⟨u i, (mem_annihilatorSubmodule_iff ω _).mpr (h (αf i))⟩ :
          annihilatorSubmodule K V (r + 1) ω)) :=
      ((annihilatorSubmodule K V (r + 1) ω).subtype.linearIndependent_iff
        (annihilatorSubmodule K V (r + 1) ω).ker_subtype).mp hli
    have : Module.Finite K (annihilatorSubmodule K V (r + 1) ω) :=
      (finrank_annihilatorSubmodule_le hω).left
    exact (isDecomposable_iff_finrank_annihilatorSubmodule hω).mpr
      (le_antisymm (finrank_annihilatorSubmodule_le hω).right
        (by simpa [Fintype.card_fin] using huW.fintype_card_le_finrank))

/-- **Sylvester–Plücker characterization**: relative to `b : Basis (Fin n) K V` over an arbitrary
field `K`, `ω : ⋀[K]^(r + 1) V` is decomposable if and only if `SatisfiesSylvesterPluecker`
holds on `pluckerCoords b (r + 1) ω`. -/
theorem isDecomposable_iff_sylvesterPluecker {n r : ℕ} (b : Module.Basis (Fin n) K V)
    (ω : ⋀[K]^(r + 1) V) :
    IsDecomposable K V (r + 1) ω ↔ SatisfiesSylvesterPluecker (pluckerCoords b (r + 1) ω) :=
  (isDecomposable_iff_contractVec_wedge ω).trans
    (contractVec_wedge_eq_zero_iff_sylvesterPluecker b ω)

end FieldDecomposable

section ExteriorSquareAndKlein

section GeneralTwo

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private theorem ι_mul_comm_neg (x y : M) :
    ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y =
      -(ExteriorAlgebra.ι R y * ExteriorAlgebra.ι R x) := by
  apply eq_neg_of_add_eq_zero_right
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (x + y)
  simp only [map_add, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact h

private theorem ιMulti_mul_ι_comm (k : ℕ) (w : Fin k → M) (x : M) :
    ExteriorAlgebra.ιMulti R k w * ExteriorAlgebra.ι R x =
      (-1 : R) ^ k • (ExteriorAlgebra.ι R x * ExteriorAlgebra.ιMulti R k w) := by
  induction k with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih (Matrix.vecTail w), mul_smul_comm,
      ← mul_assoc, ι_mul_comm_neg, neg_mul, mul_assoc, smul_neg, ← neg_one_smul R, smul_smul,
      pow_succ', neg_one_mul]

/-- Every decomposable `k`-vector `ω` with `k ≥ 1` satisfies `ω ∧ ω = 0` in `⋀[R]^(k + k) M`
over any commutative ring `R`. -/
theorem wedge_self_eq_zero_of_isDecomposable {k : ℕ} (hk : 1 ≤ k) {ω : ⋀[R]^k M}
    (hω : IsDecomposable R M k ω) : exteriorPower.wedge R M k k ω ω = 0 := by
  obtain ⟨c, v, rfl⟩ := hω
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  suffices h : exteriorPower.wedge R M k k (exteriorPower.ιMulti R k v)
      (exteriorPower.ιMulti R k v) = 0 by rw [h, smul_zero]
  apply Subtype.ext; rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul,
    exteriorPower.ιMulti_apply_coe]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc (ExteriorAlgebra.ι R (v 0)),
    ← mul_assoc (ExteriorAlgebra.ιMulti R r (Matrix.vecTail v)) (ExteriorAlgebra.ι R (v 0)),
    ιMulti_mul_ι_comm, smul_mul_assoc, mul_smul_comm,
    mul_assoc (ExteriorAlgebra.ι R (v 0)) (ExteriorAlgebra.ιMulti R r (Matrix.vecTail v)),
    ← mul_assoc (ExteriorAlgebra.ι R (v 0)) (ExteriorAlgebra.ι R (v 0)),
    ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]
  rfl

private theorem wedge_ιMulti_two (u w : Fin 2 → M) :
    (exteriorPower.wedge R M 2 2 (exteriorPower.ιMulti R 2 u) (exteriorPower.ιMulti R 2 w) :
        ExteriorAlgebra R M) =
      ExteriorAlgebra.ιMulti R 4 (Fin.append u w) := by
  rw [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe,
    show Fin.append u w = ![u 0, u 1, w 0, w 1] by ext i; fin_cases i <;> rfl]
  simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, Matrix.vecTail,
    mul_assoc]

/-- Laplace expansion along the first two rows for `pairingDual` on `⋀[R]^2 M ∧ ⋀[R]^2 M` over
any commutative ring `R`. -/
theorem pairingDual_wedge_two_two (g : Fin 4 → Module.Dual R M) (ω₁ ω₂ : ⋀[R]^2 M) :
    let P : Fin 4 → Fin 4 → ⋀[R]^2 M → R := fun a b ω =>
      exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![g a, g b]) ω
    exteriorPower.pairingDual R M 4 (exteriorPower.ιMulti R 4 g)
        (exteriorPower.wedge R M 2 2 ω₁ ω₂) =
      P 0 1 ω₁ * P 2 3 ω₂ - P 0 2 ω₁ * P 1 3 ω₂ + P 0 3 ω₁ * P 1 2 ω₂ +
        P 1 2 ω₁ * P 0 3 ω₂ - P 1 3 ω₁ * P 0 2 ω₂ + P 2 3 ω₁ * P 0 1 ω₂ := by
  intro P
  let L₁ := LinearMap.llcomp R (⋀[R]^2 M) (⋀[R]^4 M) R
    (exteriorPower.pairingDual R M 4 (exteriorPower.ιMulti R 4 g)) ∘ₗ exteriorPower.wedge R M 2 2
  let Pm (a b : Fin 4) := exteriorPower.pairingDual R M 2 (exteriorPower.ιMulti R 2 ![g a, g b])
  let L₂ := (Pm 0 1).smulRight (Pm 2 3) - (Pm 0 2).smulRight (Pm 1 3) +
    (Pm 0 3).smulRight (Pm 1 2) + (Pm 1 2).smulRight (Pm 0 3) -
    (Pm 1 3).smulRight (Pm 0 2) + (Pm 2 3).smulRight (Pm 0 1)
  change L₁ ω₁ ω₂ = L₂ ω₁ ω₂
  refine congrArg (fun φ : ⋀[R]^2 M →ₗ[R] ⋀[R]^2 M →ₗ[R] R => φ ω₁ ω₂)
    (exteriorPower_linearMap_ext fun u => exteriorPower_linearMap_ext fun w => ?_)
  dsimp [L₁, L₂, Pm]
  rw [show exteriorPower.wedge R M 2 2 (exteriorPower.ιMulti R 2 u) (exteriorPower.ιMulti R 2 w) =
      exteriorPower.ιMulti R 4 ![u 0, u 1, w 0, w 1] from Subtype.ext (by
        rw [wedge_ιMulti_two, exteriorPower.ιMulti_apply_coe]
        congr 1; ext i; fin_cases i <;> rfl),
    exteriorPower.pairingDual_ιMulti_ιMulti]
  simp only [exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove]; ring

/-- In an ordered basis `b : Basis (Fin n) R M` over any commutative ring `R`, the `I`-coordinate
of `ω ∧ ω` for `ω : ⋀[R]^2 M` equals twice the quadratic Klein expression in
`pluckerCoords b 2 ω`. -/
theorem pluckerCoords_wedge_self_two {V : Type v} [AddCommGroup V] [Module R V] {n : ℕ}
    (b : Module.Basis (Fin n) R V) (ω : ⋀[R]^2 V) (f : Fin 4 → Fin n) :
    let q := fun i j => plueckerAltEval (pluckerCoords b 2 ω) ![i, j]
    exteriorPower.pairingDual R V 4 (exteriorPower.ιMulti R 4 (b.coord ∘ f))
        (exteriorPower.wedge R V 2 2 ω ω) =
      2 * (q (f 0) (f 1) * q (f 2) (f 3) - q (f 0) (f 2) * q (f 1) (f 3) +
        q (f 0) (f 3) * q (f 1) (f 2)) := by
  intro q
  rw [pairingDual_wedge_two_two (b.coord ∘ f) ω ω]
  have hp (a c : Fin 4) : exteriorPower.pairingDual R V 2
      (exteriorPower.ιMulti R 2 ![b.coord (f a), b.coord (f c)]) ω = q (f a) (f c) := by
    rw [show ![b.coord (f a), b.coord (f c)] = b.coord ∘ ![f a, f c] from by
      ext i; fin_cases i <;> rfl, pairingDual_coord_eq_plueckerAltEval]
  simp only [Function.comp_apply, hp]
  ring

/-- For `b : Basis (Fin 4) R M` over any commutative ring `R`, the top coordinate of `ω ∧ ω`
equals `2 * kleinQuadric (pluckerCoords b 2 ω)`. -/
theorem kleinQuadric_pluckerCoords_wedge_two {V : Type v} [AddCommGroup V] [Module R V]
    (b : Module.Basis (Fin 4) R V) (ω : ⋀[R]^2 V) :
    pluckerCoords b 4 (exteriorPower.wedge R V 2 2 ω ω) ⟨id, strictMono_id⟩ =
      2 * kleinQuadric (pluckerCoords b 2 ω) := by
  let I₀ : PlueckerIdx 4 4 := ⟨id, strictMono_id⟩
  change pluckerCoords b 4 (exteriorPower.wedge R V 2 2 ω ω) I₀ =
    2 * kleinQuadric (pluckerCoords b 2 ω)
  rw [pluckerCoords_apply b 4 (exteriorPower.wedge R V 2 2 ω ω) I₀,
    ← pairingDual_ιMulti_eq_ιMultiDual, ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard,
    pluckerCoords_wedge_self_two b ω id]
  have hq : ∀ (i j : Fin 4) (hij : i < j),
      plueckerAltEval (pluckerCoords b 2 ω) ![i, j] =
        pluckerCoords b 2 ω (plueckerPair4 i j hij) := fun i j hij => by
    rw [← plueckerPair4_val i j hij, plueckerAltEval_sorted]
  dsimp only [id_eq]
  rw [hq 0 1 (by decide), hq 2 3 (by decide), hq 0 2 (by decide), hq 1 3 (by decide),
    hq 0 3 (by decide), hq 1 2 (by decide)]

end GeneralTwo

section FieldTwo

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

private theorem exists_finite_submodule_mem {k : ℕ} (ω : ⋀[K]^k V) :
    ∃ (U : Submodule K V) (_ : Module.Finite K U) (ωU : ⋀[K]^k U),
      exteriorPower.map k U.subtype ωU = ω := by
  refine Submodule.span_induction (p := fun y _ => ∀ hy : y ∈ ⋀[K]^k V,
      ∃ (U : Submodule K V) (_ : Module.Finite K U) (ωU : ⋀[K]^k U),
        exteriorPower.map k U.subtype ωU = ⟨y, hy⟩)
    ?_ (fun _ => ⟨⊥, inferInstance, 0, Subtype.ext (by simp)⟩) ?_ ?_
    (by rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact ω.property) ω.property
  · rintro _ ⟨v, rfl⟩ _
    exact ⟨Submodule.span K (Set.range v), Module.Finite.span_of_finite K (Set.finite_range v),
      exteriorPower.ιMulti K k fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩,
      Subtype.ext (by rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe]; rfl)⟩
  · rintro a b ha hb iha ihb _
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree] at ha hb
    obtain ⟨U₁, _, ω₁, h₁⟩ := iha ha; obtain ⟨U₂, _, ω₂, h₂⟩ := ihb hb
    refine ⟨U₁ ⊔ U₂, inferInstance, exteriorPower.map k (Submodule.inclusion le_sup_left) ω₁ +
      exteriorPower.map k (Submodule.inclusion le_sup_right) ω₂, ?_⟩
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
      ← exteriorPower.map_comp]
    change exteriorPower.map k U₁.subtype ω₁ + exteriorPower.map k U₂.subtype ω₂ = _
    rw [h₁, h₂]; rfl
  · rintro c a ha iha _
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree] at ha
    obtain ⟨U, hfin, ωU, hU⟩ := iha ha
    exact ⟨U, hfin, c • ωU, by rw [map_smul, hU]; rfl⟩

private theorem exteriorPower_map_wedge_two {M' N' : Type*} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] (f : M' →ₗ[K] N') (ω₁ ω₂ : ⋀[K]^2 M') :
    exteriorPower.map 4 f (exteriorPower.wedge K M' 2 2 ω₁ ω₂) =
      exteriorPower.wedge K N' 2 2 (exteriorPower.map 2 f ω₁) (exteriorPower.map 2 f ω₂) := by
  refine LinearMap.congr_fun (exteriorPower_linearMap_ext
    (φ := (exteriorPower.map (2 + 2) f).comp ((exteriorPower.wedge K M' 2 2).flip ω₂))
    (ψ := ((exteriorPower.wedge K N' 2 2).flip (exteriorPower.map 2 f ω₂)).comp
      (exteriorPower.map 2 f)) fun u => ?_) ω₁
  refine LinearMap.congr_fun (exteriorPower_linearMap_ext
    (φ := (exteriorPower.map (2 + 2) f).comp
      (exteriorPower.wedge K M' 2 2 (exteriorPower.ιMulti K 2 u)))
    (ψ := (exteriorPower.wedge K N' 2 2 (exteriorPower.map 2 f (exteriorPower.ιMulti K 2 u))).comp
      (exteriorPower.map 2 f)) fun w => Subtype.ext ?_) ω₂
  dsimp only [LinearMap.comp_apply]
  rw [show exteriorPower.wedge K M' 2 2 (exteriorPower.ιMulti K 2 u)
      (exteriorPower.ιMulti K 2 w) = exteriorPower.ιMulti K 4 (Fin.append u w) from
      Subtype.ext (wedge_ιMulti_two u w),
    exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
    exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe, wedge_ιMulti_two,
    show f ∘ Fin.append u w = Fin.append (f ∘ u) (f ∘ w) from by
      ext i; fin_cases i <;> rfl]

/-- Over any field `K` with `(2 : K) ≠ 0`, a bivector `ω : ⋀[K]^2 V` is decomposable if and only if
`ω ∧ ω = 0` in `⋀[K]^4 V`. -/
theorem isDecomposable_two_iff_wedge_self_eq_zero (h2 : (2 : K) ≠ 0) (ω : ⋀[K]^2 V) :
    IsDecomposable K V 2 ω ↔ exteriorPower.wedge K V 2 2 ω ω = 0 := by
  refine ⟨wedge_self_eq_zero_of_isDecomposable (by norm_num), fun hw => ?_⟩
  obtain ⟨U, _, ωU, rfl⟩ := exists_finite_submodule_mem ω
  have hwU : exteriorPower.wedge K U 2 2 ωU ωU = 0 :=
    exteriorPower.map_injective_field (n := 4) U.injective_subtype
      (by rw [exteriorPower_map_wedge_two, hw, map_zero])
  let b := Module.finBasis K U
  have hq : SatisfiesSylvesterPluecker (pluckerCoords b 2 ωU) := fun r' hk α β => by
    obtain rfl : r' = 1 := (Nat.succ.inj hk).symm
    dsimp only [SatisfiesSylvesterPluecker]
    let f : Fin 4 → Fin (Module.finrank K U) := ![α 0, β 0, β 1, β 2]
    have hq0 := congrArg
      (exteriorPower.pairingDual K U 4 (exteriorPower.ιMulti K 4 (b.coord ∘ f))) hwU
    rw [map_zero, pluckerCoords_wedge_self_two b ωU f] at hq0
    have hq := (mul_eq_zero.mp hq0).resolve_left h2
    let p := pluckerCoords b 2 ωU
    change plueckerAltEval p ![α 0, β 0] * plueckerAltEval p ![β 1, β 2] -
      plueckerAltEval p ![α 0, β 1] * plueckerAltEval p ![β 0, β 2] +
      plueckerAltEval p ![α 0, β 2] * plueckerAltEval p ![β 0, β 1] = 0 at hq
    have hb (i : Fin 3) : ![α 0, β i] = Fin.snoc α (β i) := by ext j; fin_cases j <;> rfl
    rw [hb 0, hb 1, hb 2,
      show ![β 1, β 2] = β ∘ Fin.succAbove 0 from by ext i; fin_cases i <;> rfl,
      show ![β 0, β 2] = β ∘ Fin.succAbove 1 from by ext i; fin_cases i <;> rfl,
      show ![β 0, β 1] = β ∘ Fin.succAbove 2 from by ext i; fin_cases i <;> rfl] at hq
    rw [Fin.sum_univ_three]; simpa [sub_eq_add_neg] using hq
  obtain ⟨c, v, hv⟩ := (isDecomposable_iff_sylvesterPluecker b ωU).mpr hq
  exact ⟨c, U.subtype ∘ v, by rw [hv, map_smul, exteriorPower.map_apply_ιMulti]⟩

/-- **Klein quadric characterization** on `G(2, 4)`: relative to `b : Basis (Fin 4) K V` over an
arbitrary field `K` (including characteristic `2`), a nonzero bivector `ω : ⋀[K]^2 V` is
decomposable if and only if `kleinQuadric (pluckerCoords b 2 ω) = 0`. -/
theorem isDecomposable_two_iff_kleinQuadric (b : Module.Basis (Fin 4) K V) {ω : ⋀[K]^2 V}
    (hω : ω ≠ 0) :
    IsDecomposable K V 2 ω ↔ kleinQuadric (pluckerCoords b 2 ω) = 0 :=
  (isDecomposable_iff_isPlueckerDecomposable b hω).trans
    (klein_quadric_g24_decomposable_iff fun h =>
      hω (pluckerCoords_injective b 2 (h.trans (map_zero _).symm)))

private example {K₀ : Type*} [Field K₀] (h2 : (2 : K₀) = 0) :
    let b := Pi.basisFun K₀ (Fin 4)
    let ω : ⋀[K₀]^2 (Fin 4 → K₀) :=
      exteriorPower.ιMulti K₀ 2 ![b 0, b 1] + exteriorPower.ιMulti K₀ 2 ![b 2, b 3]
    ω ≠ 0 ∧ exteriorPower.wedge K₀ (Fin 4 → K₀) 2 2 ω ω = 0 ∧
      kleinQuadric (pluckerCoords b 2 ω) ≠ 0 ∧ ¬ IsDecomposable K₀ (Fin 4 → K₀) 2 ω := by
  intro b ω
  let I₀₁ := plueckerPair4 0 1 (by decide); let I₂₃ := plueckerPair4 2 3 (by decide)
  have hval (J : PlueckerIdx 4 2) : pluckerCoords b 2 ω J =
      (if I₀₁ = J then 1 else 0) + (if I₂₃ = J then 1 else 0) := by
    have hbas {i j : Fin 4} (hij : i < j) : exteriorPower.ιMulti K₀ 2 ![b i, b j] =
        b.exteriorPower 2 (pluckerIdxEquivPowersetCard 4 2 (plueckerPair4 i j hij)) := by
      rw [show ![b i, b j] = b ∘ ![i, j] from by ext a; fin_cases a <;> rfl,
        exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        ofFinEmbEquiv_symm_pluckerIdxEquivPowersetCard, plueckerPair4_val]
    dsimp [ω]; rw [hbas (by decide : (0 : Fin 4) < 1), hbas (by decide : (2 : Fin 4) < 3),
      map_add, Pi.add_apply, pluckerCoords_basis, pluckerCoords_basis]
  have hω : ω ≠ 0 := fun h => by
    simpa [hval, show I₂₃ ≠ I₀₁ by decide] using congrArg (fun x => pluckerCoords b 2 x I₀₁) h
  have hwedge : exteriorPower.wedge K₀ (Fin 4 → K₀) 2 2 ω ω = 0 := pluckerCoords_injective b 4
    (funext fun I => by
      have hI : I = (⟨id, strictMono_id⟩ : PlueckerIdx 4 4) := Subtype.ext (funext fun j => by
        have h01 := I.property (by decide : (0 : Fin 4) < 1)
        have h12 := I.property (by decide : (1 : Fin 4) < 2)
        have h23 := I.property (by decide : (2 : Fin 4) < 3)
        have h3 := (I.val 3).isLt; fin_cases j <;> simp <;> omega)
      rw [map_zero, Pi.zero_apply, hI, kleinQuadric_pluckerCoords_wedge_two, h2, zero_mul])
  have hkq : kleinQuadric (pluckerCoords b 2 ω) ≠ 0 := by
    have hz {J} (h₁ : I₀₁ ≠ J) (h₂ : I₂₃ ≠ J) : pluckerCoords b 2 ω J = 0 := by
      rw [hval]; simp [h₁, h₂]
    dsimp [kleinQuadric]
    rw [show pluckerCoords b 2 ω I₀₁ = 1 by rw [hval]; simp [show I₂₃ ≠ I₀₁ by decide],
      show pluckerCoords b 2 ω I₂₃ = 1 by rw [hval]; simp [show I₀₁ ≠ I₂₃ by decide],
      hz (by decide) (by decide), hz (by decide) (by decide), hz (by decide) (by decide),
      hz (by decide) (by decide)]
    simp
  exact ⟨hω, hwedge, hkq, fun hd => hkq ((isDecomposable_two_iff_kleinQuadric b hω).mp hd)⟩

end FieldTwo
end ExteriorSquareAndKlein
end DecomposabilityAndKlein
end Cslib.ForMathlib.AlgebraicGeometry.PluckerEmbedding
