/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical `t`-designs, harmonic polynomials, and zonal moments

A finite nonempty subset `X` of a sphere `{v : EuclideanSpace ℝ (Fin d) | ‖v‖ = r}` (`r > 0`) is
a spherical `t`-design ([DelsarteGoethalsSeidel1977]) if every homogeneous harmonic polynomial `P`
of degree `1 ≤ m ≤ t` has vanishing sum `∑ v ∈ X, P(v) = 0`.

## Main definitions and results

* `Cslib.ForMathlib.SphericalDesign.laplacian`, `Cslib.ForMathlib.SphericalDesign.IsHarmonic`:
  formal Laplacian `∑ i, ∂²/∂xᵢ²` on `MvPolynomial (Fin d) ℝ`.
* `Cslib.ForMathlib.SphericalDesign.IsSphericalDesign`: spherical `t`-design predicate on a finite
  nonempty subset of a positive-radius sphere in `EuclideanSpace ℝ (Fin d)`.
* `Cslib.ForMathlib.SphericalDesign.sphericalZonalCoeff`: isotropic spherical moment constant
  `c_{d, m}(r) = r^m (∏_{i < m/2} (2i + 1)) / (∏_{i < m/2} (d + 2i))` for even `m` (`0` for odd).
* `Cslib.ForMathlib.SphericalDesign.isSphericalDesign_iff_zonalMoments`: **Delsarte–Goethals–Seidel
  zonal-moment equivalence**, proved in both directions via the explicit harmonic zonal
  polynomials `Z_m(u, ·)` and the apolar pairing `apolar P Q` satisfying
  `apolar P (‖x‖² R) = apolar (Δ P) R`.
* `Cslib.ForMathlib.SphericalDesign.IsSphericalDesign.weightedSum_zonalMoment`: Venkov's all-shell
  radial-weight composition theorem ([Venkov2001]) for union of spherical `t`-design shells.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 (`DelsarteGoethalsSeidel1977`).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 (`Venkov2001`).
-/

public section

namespace Cslib.ForMathlib.SphericalDesign

open MvPolynomial

section Definitions

/-- Formal Laplacian `Δ P = ∑ i, ∂ᵢ (∂ᵢ P)` on `MvPolynomial (Fin d) ℝ`. -/
@[expose] noncomputable def laplacian {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, pderiv i (pderiv i P)

/-- A multivariate polynomial is harmonic if its formal Laplacian vanishes. -/
@[expose] def IsHarmonic {d : ℕ} (P : MvPolynomial (Fin d) ℝ) : Prop :=
  laplacian P = 0

/-- A finite nonempty subset `X` of a sphere `{v | ‖v‖ = r}` (`r > 0`) is a spherical `t`-design
if every homogeneous harmonic polynomial of degree `1 ≤ m ≤ t` sums to `0` over `X`. -/
@[expose] def IsSphericalDesign {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (t : ℕ) : Prop :=
  X.Nonempty ∧
    (∃ r : ℝ, 0 < r ∧ ∀ v ∈ X, ‖v‖ = r) ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ t → ∀ P : MvPolynomial (Fin d) ℝ,
        P.IsHomogeneous m → IsHarmonic P → ∑ v ∈ X, eval v.ofLp P = 0

/-- Isotropic spherical moment factor `∫_{S^{d-1}(r)} ⟪u/‖u‖, v⟫^m dσ(v)`. -/
@[expose] noncomputable def sphericalZonalCoeff (d m : ℕ) (r : ℝ) : ℝ :=
  if Even m then
    r ^ m * (∏ i ∈ Finset.range (m / 2), ((2 * i + 1 : ℕ) : ℝ)) /
      (∏ i ∈ Finset.range (m / 2), ((d + 2 * i : ℕ) : ℝ))
  else 0

theorem IsSphericalDesign.mono {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {t t' : ℕ}
    (hX : IsSphericalDesign X t) (ht : t' ≤ t) : IsSphericalDesign X t' :=
  ⟨hX.1, hX.2.1, fun m hm1 hm2 P hhom hharm => hX.2.2 m hm1 (hm2.trans ht) P hhom hharm⟩

theorem zero_lt_dim_of_on_sphere {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : X.Nonempty) (hsph : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ X, ‖v‖ = r) : 0 < d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  obtain ⟨v, hv⟩ := hne
  obtain ⟨r, hr, hvr⟩ := hsph
  have hv0 : v = 0 := Subsingleton.elim v 0
  have hvn := hvr v hv
  rw [hv0, norm_zero] at hvn
  linarith

theorem isSphericalDesign_zero_of_on_sphere {d : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : X.Nonempty) (hsph : ∃ r : ℝ, 0 < r ∧ ∀ v ∈ X, ‖v‖ = r) :
    IsSphericalDesign X 0 :=
  ⟨hne, hsph, fun m hm1 hm0 => by omega⟩

end Definitions

section Scaling

private theorem eval_smul_of_isHomogeneous {d m : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous m) (c : ℝ) (v : Fin d → ℝ) :
    eval (c • v) P = c ^ m * eval v P := by
  simpa only [smul_eq_mul] using hP.eval_smul c v

/-- Rescaling a spherical configuration by any positive scalar `c > 0` preserves spherical
`t`-designness (connecting radius-`r` lattice shells to unit-sphere designs). -/
theorem isSphericalDesign_image_smul_iff {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {t : ℕ} {c : ℝ} (hc : 0 < c) :
    IsSphericalDesign (X.image (c • ·)) t ↔ IsSphericalDesign X t := by
  have hinj : Function.Injective (fun v : EuclideanSpace ℝ (Fin d) => c • v) :=
    smul_right_injective _ hc.ne'
  constructor
  · rintro ⟨hne, ⟨r, hr, hnorm⟩, hharm⟩
    have hne' : X.Nonempty := by
      obtain ⟨y, hy⟩ := hne
      rcases Finset.mem_image.1 hy with ⟨v, hv, _⟩
      exact ⟨v, hv⟩
    refine ⟨hne', ⟨r / c, div_pos hr hc, fun v hv => ?_⟩, fun m hm1 hmt P hP hΔ => ?_⟩
    · have h1 := hnorm (c • v) (Finset.mem_image_of_mem _ hv)
      rw [norm_smul, Real.norm_of_nonneg hc.le] at h1
      exact (eq_div_iff hc.ne').2 (by linarith)
    · have hsum := hharm m hm1 hmt P hP hΔ
      rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hsum
      have hfac : ∀ v ∈ X, eval (c • v).ofLp P = c ^ m * eval v.ofLp P := fun v _ =>
        eval_smul_of_isHomogeneous hP c v.ofLp
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum] at hsum
      exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero m hc.ne')
  · rintro ⟨hne, ⟨r, hr, hnorm⟩, hharm⟩
    refine ⟨hne.image _, ⟨c * r, mul_pos hc hr, ?_⟩, fun m hm1 hmt P hP hΔ => ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨v, hv, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hc.le, hnorm v hv]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      have hfac : ∀ v ∈ X, eval (c • v).ofLp P = c ^ m * eval v.ofLp P := fun v _ =>
        eval_smul_of_isHomogeneous hP c v.ofLp
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, hharm m hm1 hmt P hP hΔ, mul_zero]

end Scaling

section ApolarBackward

private noncomputable def monoFact {d : ℕ} (α : Fin d →₀ ℕ) : ℝ :=
  ∏ i : Fin d, ((α i).factorial : ℝ)

private noncomputable def apolar {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ α ∈ P.support ∩ Q.support, P.coeff α * Q.coeff α * monoFact α

private theorem apolar_eq_sum_of_subset {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    {S : Finset (Fin d →₀ ℕ)} (hS : P.support ∩ Q.support ⊆ S) :
    apolar P Q = ∑ α ∈ S, P.coeff α * Q.coeff α * monoFact α := by
  refine Finset.sum_subset hS fun α _ hnot => ?_
  simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, not_and_or, not_not] at hnot
  rcases hnot with h | h <;> simp only [h, zero_mul, mul_zero]

private theorem apolar_symm {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    apolar P Q = apolar Q P := by
  simp only [apolar, Finset.inter_comm]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem apolar_smul_right {d : ℕ} (c : ℝ) (P Q : MvPolynomial (Fin d) ℝ) :
    apolar P (C c * Q) = c * apolar P Q := by
  have hs : P.support ∩ (C c * Q).support ⊆ P.support ∩ Q.support := by
    intro α hα
    simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hα ⊢
    exact ⟨hα.1, fun h => hα.2 (by rw [h, mul_zero])⟩
  rw [apolar_eq_sum_of_subset P (C c * Q) hs, apolar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [MvPolynomial.coeff_C_mul]
  ring

private theorem apolar_smul_left {d : ℕ} (c : ℝ) (P Q : MvPolynomial (Fin d) ℝ) :
    apolar (C c * P) Q = c * apolar P Q := by
  rw [apolar_symm, apolar_smul_right, apolar_symm]

private theorem apolar_add_left {d : ℕ} (P₁ P₂ Q : MvPolynomial (Fin d) ℝ) :
    apolar (P₁ + P₂) Q = apolar P₁ Q + apolar P₂ Q := by
  let S := (P₁ + P₂).support ∪ P₁.support ∪ P₂.support
  have hs0 : (P₁ + P₂).support ∩ Q.support ⊆ S :=
    Finset.inter_subset_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs1 : P₁.support ∩ Q.support ⊆ S :=
    Finset.inter_subset_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have hs2 : P₂.support ∩ Q.support ⊆ S := Finset.inter_subset_left.trans Finset.subset_union_right
  rw [apolar_eq_sum_of_subset _ _ hs0, apolar_eq_sum_of_subset _ _ hs1,
    apolar_eq_sum_of_subset _ _ hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

private theorem apolar_sum_left {d : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial (Fin d) ℝ) (Q : MvPolynomial (Fin d) ℝ) :
    apolar (∑ i ∈ s, P i) Q = ∑ i ∈ s, apolar (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, apolar, MvPolynomial.support_zero, Finset.empty_inter,
      Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, apolar_add_left, ih, Finset.sum_insert hi]

private theorem apolar_sum_right {d : ℕ} {ι : Type*} (s : Finset ι)
    (P : MvPolynomial (Fin d) ℝ) (Q : ι → MvPolynomial (Fin d) ℝ) :
    apolar P (∑ i ∈ s, Q i) = ∑ i ∈ s, apolar P (Q i) := by
  rw [apolar_symm, apolar_sum_left]
  exact Finset.sum_congr rfl fun i _ => apolar_symm (Q i) P

private theorem coeff_X_mul_eq {d : ℕ} (i : Fin d) (R : MvPolynomial (Fin d) ℝ)
    (α : Fin d →₀ ℕ) :
    (X i * R).coeff α = if 1 ≤ α i then R.coeff (α - Finsupp.single i 1) else 0 := by
  rw [mul_comm (X i) R]
  by_cases h1 : 1 ≤ α i
  · have hα : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
          tsub_zero, add_zero]
    rw [ite_eq_left_iff.2 fun h => absurd h1 h]
    conv_lhs => rw [hα]
    exact MvPolynomial.coeff_mul_X _ i R
  · rw [ite_eq_right_iff.2 fun h => absurd h h1, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases Finset.mem_antidiagonal.1 hp with hp'
    have h0 : α i = 0 := by omega
    have hpi : p.1 i + p.2 i = 0 := by
      have := congrArg (fun f : Fin d →₀ ℕ => f i) hp'
      simpa only [Finsupp.add_apply, h0] using this
    have hp2i : p.2 i = 0 := by omega
    have hne : p.2 ≠ Finsupp.single i 1 := fun h => by
      have := congrArg (fun f : Fin d →₀ ℕ => f i) h
      simp only [hp2i, Finsupp.single_eq_same] at this
      omega
    rw [MvPolynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h.symm hne, mul_zero]

private theorem monoFact_add_single {d : ℕ} (m : Fin d →₀ ℕ) (i : Fin d) :
    monoFact (m + Finsupp.single i 1) = ((m i + 1 : ℕ) : ℝ) * monoFact m := by
  simp only [monoFact]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hhead : ((m + Finsupp.single i (1 : ℕ) : Fin d →₀ ℕ) i).factorial =
      (m i + 1) * (m i).factorial := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  rw [hhead, Nat.cast_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]

private theorem apolar_X_mul {d : ℕ} (P R : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    apolar P (X i * R) = apolar (pderiv i P) R := by
  let S₀ := P.support ∩ (X i * R).support
  let S₁ := (pderiv i P).support ∩ R.support
  have h1_mem : ∀ α ∈ S₀, 1 ≤ α i := fun α hα => by
    simp only [S₀, Finset.mem_inter, MvPolynomial.mem_support_iff, coeff_X_mul_eq] at hα
    by_contra h
    simp only [h, ↓reduceIte] at hα
    exact hα.2 rfl
  have hadd : ∀ α : Fin d →₀ ℕ, 1 ≤ α i → (α - Finsupp.single i 1) + Finsupp.single i 1 = α :=
    fun α h1 => by
      ext j
      by_cases hj : j = i
      · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
          tsub_zero, add_zero]
  refine Finset.sum_nbij' (fun α => α - Finsupp.single i 1) (fun m => m + Finsupp.single i 1)
    ?_ ?_ ?_ ?_ ?_
  · intro α hα
    have h1 := h1_mem α hα
    simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, coeff_X_mul_eq, h1, ↓reduceIte]
      at hα
    simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv,
      hadd α h1]
    exact ⟨mul_ne_zero hα.1 (by positivity :
      (((α - Finsupp.single i (1 : ℕ) : Fin d →₀ ℕ) i : ℝ) + 1) ≠ 0), hα.2⟩
  · intro m hm
    simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hP : P.coeff (m + Finsupp.single i 1) ≠ 0 := fun h => by
      simp only [h, zero_mul, ne_eq, not_true_eq_false, false_and] at hm
    simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, coeff_X_mul_eq,
      Finsupp.add_apply, Finsupp.single_eq_same, le_add_self, ↓reduceIte,
      add_tsub_cancel_right]
    exact ⟨hP, hm.2⟩
  · intro α hα; exact hadd α (h1_mem α hα)
  · intro m _; exact add_tsub_cancel_right m (Finsupp.single i 1)
  · intro α hα
    have h1 := h1_mem α hα
    have hXcoeff : (X i * R).coeff α = R.coeff (α - Finsupp.single i 1) := by
      rw [coeff_X_mul_eq, ite_eq_left_iff.2 fun h => absurd h1 h]
    rw [hXcoeff]
    conv_lhs => rw [← hadd α h1, monoFact_add_single]
    rw [hadd α h1, MvPolynomial.coeff_pderiv, hadd α h1, Nat.cast_add, Nat.cast_one]
    ring

private theorem apolar_sq_sum_mul {d : ℕ} (P R : MvPolynomial (Fin d) ℝ) :
    apolar P ((∑ i : Fin d, X i ^ 2) * R) = apolar (laplacian P) R := by
  rw [Finset.sum_mul, apolar_sum_right, laplacian, apolar_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq, mul_assoc, apolar_X_mul, apolar_X_mul]

private noncomputable def dirDeriv {d : ℕ} (v : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, C (v i) * pderiv i P

private theorem apolar_dirDeriv {d : ℕ} (v : Fin d → ℝ) (P R : MvPolynomial (Fin d) ℝ) :
    apolar P ((∑ i : Fin d, C (v i) * X i) * R) = apolar (dirDeriv v P) R := by
  rw [Finset.sum_mul, apolar_sum_right, dirDeriv, apolar_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, apolar_smul_right, apolar_smul_left, apolar_X_mul]

private theorem isHomogeneous_pderiv {d m : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous m) (i : Fin d) : (pderiv i P).IsHomogeneous (m - 1) := by
  intro α hα
  simp only [MvPolynomial.coeff_pderiv] at hα
  have hP0 : P.coeff (α + Finsupp.single i 1) ≠ 0 := fun h => by
    simp only [h, zero_mul, ne_eq, not_true_eq_false] at hα
  have hm := hP hP0
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp only [zero_smul])] at hm
  · simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    omega

private theorem dirDeriv_isHomogeneous {d m : ℕ} (v : Fin d → ℝ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) :
    (dirDeriv v P).IsHomogeneous (m - 1) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hC : (C (v i) : MvPolynomial (Fin d) ℝ).IsHomogeneous 0 := isHomogeneous_C _ _
  simpa only [zero_add] using hC.mul (isHomogeneous_pderiv hP i)

private theorem pderiv_monomial_mul_coord {d : ℕ} (v : Fin d → ℝ) (α : Fin d →₀ ℕ) (a : ℝ)
    (i : Fin d) :
    v i * eval v (pderiv i (monomial α a)) = (α i : ℝ) * eval v (monomial α a) := by
  by_cases hi : α i = 0
  · have hp0 : pderiv i (monomial α a) = 0 := by
      ext β
      simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero]
      by_cases hβ : β + Finsupp.single i 1 = α
      · have := congrArg (fun f : Fin d →₀ ℕ => f i) hβ
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hi] at this
        omega
      · rw [ite_eq_right_iff.2 (fun h : α = β + Finsupp.single i (1 : ℕ) => absurd h.symm hβ),
          zero_mul]
        rfl
    rw [hp0, map_zero, mul_zero, hi, Nat.cast_zero, zero_mul]
  · let α' : Fin d →₀ ℕ := α - Finsupp.single i 1
    have hadd : α' + Finsupp.single i 1 = α := by
      ext j; by_cases hj : j = i
      · subst hj
        simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
          tsub_zero, add_zero]
    have hp : pderiv i (monomial α a) = monomial α' (a * (α i : ℝ)) := by
      ext β
      simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      by_cases hβ : β = α'
      · subst hβ
        rw [ite_eq_left_iff.2 fun h => (h rfl).elim,
          ite_eq_left_iff.2 fun h => (h hadd.symm).elim]
        simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_same,
          Nat.cast_sub (Nat.pos_of_ne_zero hi), Nat.cast_one]
        ring
      · have hne : β + Finsupp.single i 1 ≠ α := fun h =>
          hβ (by dsimp only [α']; rw [← h, add_tsub_cancel_right])
        rw [ite_eq_right_iff.2 (fun h : α = β + Finsupp.single i (1 : ℕ) => absurd h.symm hne),
          ite_eq_right_iff.2 (fun h : α' = β => absurd h.symm hβ), zero_mul]
    rw [hp, eval_monomial, eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hpow : v i * v i ^ α' i = v i ^ α i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← pow_succ', Nat.sub_add_cancel
        (Nat.pos_of_ne_zero hi)]
    have htail : ∏ j ∈ Finset.univ.erase i, v j ^ α' j =
        ∏ j ∈ Finset.univ.erase i, v j ^ α j := Finset.prod_congr rfl fun j hj => by
      simp only [α', Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj),
        tsub_zero]
    rw [htail]
    calc
      v i * (a * (α i : ℝ) * (v i ^ α' i * ∏ j ∈ Finset.univ.erase i, v j ^ α j))
          = (α i : ℝ) * (a * ((v i * v i ^ α' i) *
              ∏ j ∈ Finset.univ.erase i, v j ^ α j)) := by ring
      _ = (α i : ℝ) * (a * (v i ^ α i * ∏ j ∈ Finset.univ.erase i, v j ^ α j)) := by
          rw [hpow]

private theorem eval_dirDeriv_of_isHomogeneous {d m : ℕ} (v : Fin d → ℝ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) :
    eval v (dirDeriv v P) = (m : ℝ) * eval v P := by
  have hdecomp : P = ∑ α ∈ P.support, monomial α (P.coeff α) := P.as_sum
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  have hdir_sum : dirDeriv v (∑ α ∈ P.support, monomial α (P.coeff α)) =
      ∑ α ∈ P.support, dirDeriv v (monomial α (P.coeff α)) := by
    simp only [dirDeriv, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hdir_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : ∑ i : Fin d, α i = m := by
    have hm := hP (mem_support_iff.1 hα)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])] at hm
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hm
  simp only [dirDeriv, map_sum, map_mul, eval_C,
    Finset.sum_congr rfl (fun i _ => pderiv_monomial_mul_coord v α (P.coeff α) i),
    ← Finset.sum_mul, ← hdeg, Nat.cast_sum]

private theorem apolar_linearForm_pow {d m : ℕ} (v : Fin d → ℝ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P.IsHomogeneous m) :
    apolar P ((∑ i : Fin d, C (v i) * X i) ^ m) = (m.factorial : ℝ) * eval v P := by
  induction m generalizing P with
  | zero =>
    have hC : P = C (P.coeff 0) := by
      ext α
      by_cases hα : α = 0
      · subst hα; simp only [MvPolynomial.coeff_C, ↓reduceIte]
      · have h0 : P.coeff α = 0 := by
          by_contra hc
          have hw := hP hc
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp only [zero_smul])]
            at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          exact hα (Finsupp.ext fun i => Nat.eq_zero_of_le_zero
            (hw ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
        rw [h0, MvPolynomial.coeff_C, ite_eq_right_iff.2 (fun h : (0 : Fin d →₀ ℕ) = α =>
          absurd h.symm hα)]
    rw [hC]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, eval_C]
    have hsub : (C (P.coeff 0) : MvPolynomial (Fin d) ℝ).support ∩
        (1 : MvPolynomial (Fin d) ℝ).support ⊆ {0} := by
      intro α hα
      simp only [Finset.mem_inter, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hα
      rw [Finset.mem_singleton]
      by_contra h0
      exact hα.2 (ite_eq_right_iff.2 (fun h : (0 : Fin d →₀ ℕ) = α => absurd h.symm h0))
    rw [apolar_eq_sum_of_subset _ _ hsub, Finset.sum_singleton, MvPolynomial.coeff_C,
      MvPolynomial.coeff_one]
    simp only [↓reduceIte, monoFact, Finsupp.zero_apply, Nat.factorial_zero, Nat.cast_one,
      Finset.prod_const_one, mul_one]
  | succ m ih =>
    rw [pow_succ', apolar_dirDeriv, ih (dirDeriv_isHomogeneous v hP),
      eval_dirDeriv_of_isHomogeneous v hP, Nat.factorial_succ, Nat.cast_mul]
    ring

private theorem isSphericalDesign_of_zonalMoments {d t : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : X.Nonempty) (r : ℝ) (hr : 0 < r) (hsph : ∀ v ∈ X, ‖v‖ = r)
    (hmom : ∀ m : ℕ, m ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ v ∈ X, inner ℝ u v ^ m = sphericalZonalCoeff d m r * X.card * ‖u‖ ^ m) :
    IsSphericalDesign X t := by
  refine ⟨hne, ⟨r, hr, hsph⟩, fun m hm1 hmt P hP hharm => ?_⟩
  let L : EuclideanSpace ℝ (Fin d) → MvPolynomial (Fin d) ℝ :=
    fun v => ∑ i : Fin d, C (v i) * MvPolynomial.X i
  let Q : MvPolynomial (Fin d) ℝ := ∑ i : Fin d, MvPolynomial.X i ^ 2
  have heval_L : ∀ (u v : EuclideanSpace ℝ (Fin d)), eval u.ofLp (L v) = inner ℝ u v := by
    intro u v
    simp only [L, map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
  have hpoly : (∑ v ∈ X, L v ^ m) =
      if Even m then C (sphericalZonalCoeff d m r * X.card) * Q ^ (m / 2) else 0 := by
    refine MvPolynomial.funext fun u => ?_
    let u' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
    have hu' : u'.ofLp = u := rfl
    rw [map_sum]
    have hlhs : ∑ v ∈ X, eval u (L v ^ m) = ∑ v ∈ X, inner ℝ u' v ^ m := by
      refine Finset.sum_congr rfl fun v _ => by rw [map_pow, ← hu', heval_L]
    rw [hlhs, hmom m hmt u']
    have hnormsq : eval u Q = ‖u'‖ ^ 2 := by
      simp only [Q, map_sum, map_pow, eval_X, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        hu']
    split_ifs with hev
    · rcases hev with ⟨k, rfl⟩
      have hk : (k + k) / 2 = k := by omega
      have h2k : k + k = 2 * k := by omega
      rw [map_mul, eval_C, map_pow, hnormsq, hk, h2k, ← pow_mul]
    · simp only [sphericalZonalCoeff, hev, ↓reduceIte, zero_mul, map_zero]
  have hap := congrArg (apolar P) hpoly
  have hsum_ap : apolar P (∑ v ∈ X, L v ^ m) = (m.factorial : ℝ) * ∑ v ∈ X, eval v.ofLp P := by
    rw [apolar_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => apolar_linearForm_pow v.ofLp hP
  rw [hsum_ap] at hap
  have hrhs0 : apolar P
      (if Even m then C (sphericalZonalCoeff d m r * X.card) * Q ^ (m / 2) else 0) = 0 := by
    split_ifs with hev
    · have hk_pos : 1 ≤ m / 2 := by rcases hev with ⟨k, rfl⟩; omega
      have hq : Q ^ (m / 2) = Q * Q ^ (m / 2 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
      rw [apolar_smul_right, hq]
      change sphericalZonalCoeff d m r * X.card *
          apolar P ((∑ i : Fin d, MvPolynomial.X i ^ 2) * Q ^ (m / 2 - 1)) = 0
      rw [apolar_sq_sum_mul, hharm]
      simp only [apolar, MvPolynomial.support_zero, Finset.empty_inter, Finset.sum_empty, mul_zero]
    · simp only [apolar, MvPolynomial.support_zero, Finset.inter_empty, Finset.sum_empty]
  rw [hrhs0] at hap
  exact (mul_eq_zero.1 hap).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))

end ApolarBackward

section ZonalForward

private noncomputable def zonalCoeff (d m : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      -(((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ)) /
          (2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (m : ℝ) - 2 * (j : ℝ) - 4)) *
        zonalCoeff d m j

private noncomputable def linearFormPoly {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, C (u i) * X i

private noncomputable def sqNormPoly (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, X i ^ 2

private noncomputable def zonalHarmonicPoly {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) * linearFormPoly u ^ (m - 2 * j) * sqNormPoly d ^ j

private theorem linearFormPoly_isHomogeneous {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (linearFormPoly u).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    simpa only [zero_add] using (isHomogeneous_C (Fin d) (u i)).mul (isHomogeneous_X ℝ i)

private theorem sqNormPoly_isHomogeneous (d : ℕ) : (sqNormPoly d).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
    simpa only [one_mul] using (isHomogeneous_X ℝ i).pow 2

private theorem zonalHarmonicPoly_isHomogeneous {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (zonalHarmonicPoly m u).IsHomogeneous m := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
  have h1 : (C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) * linearFormPoly u ^ (m - 2 * j)).IsHomogeneous
      (m - 2 * j) := by
    simpa only [zero_add, one_mul] using
      (isHomogeneous_C (Fin d) _).mul ((linearFormPoly_isHomogeneous u).pow (m - 2 * j))
  simpa only [Nat.sub_add_cancel hjm] using h1.mul ((sqNormPoly_isHomogeneous d).pow j)

private theorem pderiv_C_mul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    pderiv i (C c * P) = C c * pderiv i P := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]

private theorem pderiv_pow_eq {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : ℕ) (i : Fin d) :
    pderiv i (P ^ n) = C (n : ℝ) * P ^ (n - 1) * pderiv i P := by
  induction n with
  | zero => simp only [pow_zero, pderiv_one, Nat.cast_zero, map_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ', Derivation.leibniz, ih, Nat.cast_succ, Nat.add_sub_cancel]
    cases n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_add, map_zero, map_one, zero_mul, smul_eq_mul,
        mul_zero, one_mul]
    | succ m =>
      rw [show m + 1 - 1 = m from rfl, pow_succ']
      simp only [smul_eq_mul, map_add, map_one]
      ring

private theorem pderiv_linearFormPoly {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pderiv i (linearFormPoly u) = C (u i) := by
  simp only [linearFormPoly, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem pderiv_sqNormPoly {d : ℕ} (i : Fin d) :
    pderiv i (sqNormPoly d) = C 2 * X i := by
  simp only [sqNormPoly, map_sum, pderiv_pow_eq, Nat.cast_ofNat, pderiv_X, Pi.single_apply]
  have hterm : ∀ j : Fin d,
      C (2 : ℝ) * X j ^ (2 - 1) * (if j = i then 1 else 0) = if j = i then C 2 * X i else 0 :=
    fun j => by split_ifs with hji <;> [rw [hji, pow_one, mul_one]; rw [mul_zero]]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem laplacian_C_mul {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    laplacian (C c * P) = C c * laplacian P := by
  simp only [laplacian, pderiv_C_mul, Finset.mul_sum]

private theorem sum_linearForm_mul_X {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, C (u i) * X i = linearFormPoly u := rfl

private theorem sum_C_sq_eq_norm_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (C (u i ^ 2) : MvPolynomial (Fin d) ℝ) = C (‖u‖ ^ 2) := by
  rw [← map_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

private theorem pderiv_second_term1 {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (a b : ℕ) (i : Fin d) :
    pderiv i (C (a * u i) * linearFormPoly u ^ (a - 1) * sqNormPoly d ^ b) =
      C ((a * (a - 1 : ℝ)) * u i ^ 2) * linearFormPoly u ^ (a - 2) * sqNormPoly d ^ b +
        C (2 * (a : ℝ) * b) * (C (u i) * X i) * linearFormPoly u ^ (a - 1) *
          sqNormPoly d ^ (b - 1) := by
  by_cases ha : a = 0
  · subst ha; simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, zero_add]
  · rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_pow_eq, pderiv_sqNormPoly,
      pderiv_pow_eq, pderiv_linearFormPoly]
    simp only [smul_eq_mul]
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero ha), Nat.cast_one]
    have ha2 : a - 1 - 1 = a - 2 := by omega
    rw [hcast, ha2]
    simp only [map_mul, map_sub, map_one, map_ofNat, map_pow]
    ring

private theorem pderiv_second_term2 {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (a b : ℕ) (i : Fin d) :
    pderiv i (C (2 * (b : ℝ)) * X i * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1)) =
      C (2 * (b : ℝ)) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) +
        C (2 * (a : ℝ) * b) * (C (u i) * X i) * linearFormPoly u ^ (a - 1) *
            sqNormPoly d ^ (b - 1) +
          C (4 * (b : ℝ) * (b - 1)) * X i ^ 2 * linearFormPoly u ^ a * sqNormPoly d ^ (b - 2) := by
  by_cases hb : b = 0
  · subst hb; simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, zero_add]
  · have hassoc : C (2 * (b : ℝ)) * X i * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) =
        C (2 * (b : ℝ)) * (X i * (linearFormPoly u ^ a * sqNormPoly d ^ (b - 1))) := by ring
    rw [hassoc, pderiv_C_mul, Derivation.leibniz, pderiv_X_self, Derivation.leibniz,
      pderiv_pow_eq, pderiv_sqNormPoly, pderiv_pow_eq, pderiv_linearFormPoly]
    simp only [smul_eq_mul, mul_one]
    have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hb), Nat.cast_one]
    have hb2 : b - 1 - 1 = b - 2 := by omega
    rw [hcast, hb2]
    simp only [map_mul, map_sub, map_one, map_ofNat]
    ring

private theorem laplacian_linearForm_mul_sqNorm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (a b : ℕ) :
    laplacian (linearFormPoly u ^ a * sqNormPoly d ^ b) =
      C ((a : ℝ) * (a - 1) * ‖u‖ ^ 2) * linearFormPoly u ^ (a - 2) * sqNormPoly d ^ b +
        C (2 * (b : ℝ) * (d + 2 * a + 2 * b - 2)) * linearFormPoly u ^ a *
          sqNormPoly d ^ (b - 1) := by
  have hfirst : ∀ i : Fin d, pderiv i (linearFormPoly u ^ a * sqNormPoly d ^ b) =
      C ((a : ℝ) * u i) * linearFormPoly u ^ (a - 1) * sqNormPoly d ^ b +
        C (2 * (b : ℝ)) * X i * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := fun i => by
    rw [Derivation.leibniz, pderiv_pow_eq, pderiv_sqNormPoly, pderiv_pow_eq,
      pderiv_linearFormPoly]
    simp only [smul_eq_mul, map_mul]
    ring
  simp only [laplacian, hfirst, map_add, pderiv_second_term1, pderiv_second_term2,
    Finset.sum_add_distrib]
  have h1 : (∑ i : Fin d, C ((a * (a - 1 : ℝ)) * u i ^ 2) * linearFormPoly u ^ (a - 2) *
      sqNormPoly d ^ b) =
      C ((a : ℝ) * (a - 1) * ‖u‖ ^ 2) * linearFormPoly u ^ (a - 2) * sqNormPoly d ^ b := by
    rw [Finset.sum_congr rfl fun i _ => by
        rw [map_mul, mul_comm (C (a * (a - 1 : ℝ))) (C (u i ^ 2)), mul_assoc, mul_assoc],
      ← Finset.sum_mul, sum_C_sq_eq_norm_sq, ← mul_assoc (C (‖u‖ ^ 2)), ← map_mul,
      mul_comm (‖u‖ ^ 2), ← mul_assoc]
  have h2 : (∑ i : Fin d, C (2 * (a : ℝ) * b) * (C (u i) * X i) * linearFormPoly u ^ (a - 1) *
      sqNormPoly d ^ (b - 1)) =
      C (2 * (a : ℝ) * b) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := by
    rw [Finset.sum_congr rfl fun i _ => show C (2 * (a : ℝ) * b) * (C (u i) * X i) *
        linearFormPoly u ^ (a - 1) * sqNormPoly d ^ (b - 1) = (C (u i) * X i) *
        (C (2 * (a : ℝ) * b) * linearFormPoly u ^ (a - 1) * sqNormPoly d ^ (b - 1)) by ring,
      ← Finset.sum_mul, sum_linearForm_mul_X]
    by_cases ha : a = 0
    · subst ha
      simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero]
    · rw [show linearFormPoly u * (C (2 * (a : ℝ) * b) * linearFormPoly u ^ (a - 1) *
          sqNormPoly d ^ (b - 1)) = C (2 * (a : ℝ) * b) * (linearFormPoly u *
          linearFormPoly u ^ (a - 1)) * sqNormPoly d ^ (b - 1) by ring,
        ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
  have h3 : (∑ i : Fin d, C (2 * (b : ℝ)) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1)) =
      C (2 * (b : ℝ) * d) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← map_natCast (C : ℝ →+* MvPolynomial (Fin d) ℝ),
      ← mul_assoc (C (d : ℝ)), ← mul_assoc (C (d : ℝ)), ← map_mul, mul_comm (d : ℝ)]
  have h4 : (∑ i : Fin d, C (4 * (b : ℝ) * (b - 1)) * X i ^ 2 * linearFormPoly u ^ a *
      sqNormPoly d ^ (b - 2)) =
      C (4 * (b : ℝ) * (b - 1)) * linearFormPoly u ^ a * sqNormPoly d ^ (b - 1) := by
    rw [Finset.sum_congr rfl fun i _ => show C (4 * (b : ℝ) * (b - 1)) * X i ^ 2 *
        linearFormPoly u ^ a * sqNormPoly d ^ (b - 2) = X i ^ 2 * (C (4 * (b : ℝ) * (b - 1)) *
        linearFormPoly u ^ a * sqNormPoly d ^ (b - 2)) by ring, ← Finset.sum_mul]
    by_cases hb : b ≤ 1
    · have hb0 : (b : ℝ) * ((b : ℝ) - 1) = 0 := by
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> norm_num
      simp only [mul_assoc, hb0, mul_zero, map_zero, zero_mul]
    · change sqNormPoly d * _ = _
      rw [show sqNormPoly d * (C (4 * (b : ℝ) * (b - 1)) * linearFormPoly u ^ a *
          sqNormPoly d ^ (b - 2)) = C (4 * (b : ℝ) * (b - 1)) * linearFormPoly u ^ a *
          (sqNormPoly d * sqNormPoly d ^ (b - 2)) by ring,
        ← pow_succ', show b - 2 + 1 = b - 1 by omega]
  rw [h1, h2, h3, h4]
  have hcomb : (C (2 * (a : ℝ) * b) + C (2 * (a : ℝ) * b) +
      (C (2 * (b : ℝ) * d) + C (4 * (b : ℝ) * (b - 1))) : MvPolynomial (Fin d) ℝ) =
      C (2 * (b : ℝ) * (d + 2 * a + 2 * b - 2)) := by
    simp only [← map_add]
    congr 1
    ring
  rw [← hcomb]
  ring

private theorem laplacian_sum {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    laplacian (∑ i ∈ s, f i) = ∑ i ∈ s, laplacian (f i) := by
  simp only [laplacian, map_sum]
  exact Finset.sum_comm

private noncomputable def zonalTerm₁ {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  if j < m / 2 then
    C (zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ) *
        (‖u‖ ^ 2) ^ (j + 1)) *
      linearFormPoly u ^ (m - 2 * (j + 1)) * sqNormPoly d ^ j
  else 0

private noncomputable def zonalTerm₂ {d : ℕ} (m : ℕ) (u : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  if j = 0 then 0
  else
    C (zonalCoeff d m j * 2 * (j : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 2) * (‖u‖ ^ 2) ^ j) *
      linearFormPoly u ^ (m - 2 * j) * sqNormPoly d ^ (j - 1)

private theorem laplacian_zonalHarmonic_summand {d m : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {j : ℕ} (hj : j ∈ Finset.range (m / 2 + 1)) :
    laplacian (C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) * linearFormPoly u ^ (m - 2 * j) *
        sqNormPoly d ^ j) = zonalTerm₁ m u j + zonalTerm₂ m u j := by
  have hjm : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
  rw [mul_assoc (C _), laplacian_C_mul, laplacian_linearForm_mul_sqNorm]
  have h1 : C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) *
      (C (((m - 2 * j : ℕ) : ℝ) * (((m - 2 * j : ℕ) : ℝ) - 1) * ‖u‖ ^ 2) *
        linearFormPoly u ^ (m - 2 * j - 2) * sqNormPoly d ^ j) = zonalTerm₁ m u j := by
    by_cases hjlt : j < m / 2
    · have hm2 : 1 ≤ m - 2 * j := by omega
      have hsub1 : ((m - 2 * j : ℕ) : ℝ) - 1 = ((m - 2 * j - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm2, Nat.cast_one]
      have hpow : m - 2 * j - 2 = m - 2 * (j + 1) := by omega
      simp only [zonalTerm₁, hjlt, ↓reduceIte, hsub1, hpow]
      rw [← mul_assoc (C _), ← mul_assoc (C _), ← map_mul]
      have hc : zonalCoeff d m j * (‖u‖ ^ 2) ^ j *
            (((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ) * ‖u‖ ^ 2) =
          zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ) *
            (‖u‖ ^ 2) ^ (j + 1) := by
        rw [pow_succ]; ring
      rw [hc]
    · have hm_small : m - 2 * j = 0 ∨ m - 2 * j = 1 := by omega
      have hzero : ((m - 2 * j : ℕ) : ℝ) * (((m - 2 * j : ℕ) : ℝ) - 1) = 0 := by
        rcases hm_small with h0 | h0 <;> rw [h0] <;> norm_num
      simp only [zonalTerm₁, hjlt, ↓reduceIte, hzero, zero_mul, map_zero, mul_zero]
  have h2 : C (zonalCoeff d m j * (‖u‖ ^ 2) ^ j) *
      (C (2 * (j : ℝ) * ((d : ℝ) + 2 * ((m - 2 * j : ℕ) : ℝ) + 2 * j - 2)) *
        linearFormPoly u ^ (m - 2 * j) * sqNormPoly d ^ (j - 1)) = zonalTerm₂ m u j := by
    by_cases hj0 : j = 0
    · subst hj0; simp only [zonalTerm₂, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, map_zero]
    · have hconst : (d : ℝ) + 2 * ((m - 2 * j : ℕ) : ℝ) + 2 * j - 2 =
          (d : ℝ) + 2 * m - 2 * j - 2 := by
        rw [Nat.cast_sub hjm, Nat.cast_mul, Nat.cast_ofNat]; ring
      simp only [zonalTerm₂, hj0, ↓reduceIte, hconst]
      rw [← mul_assoc (C _), ← mul_assoc (C _), ← map_mul]
      have hc : zonalCoeff d m j * (‖u‖ ^ 2) ^ j *
            (2 * (j : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 2)) =
          zonalCoeff d m j * 2 * (j : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 2) * (‖u‖ ^ 2) ^ j := by
        ring
      rw [hc]
  rw [mul_add, h1, h2]

private theorem zonalTerm_cancel {d m : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d))
    {j : ℕ} (hj : j < m / 2) : zonalTerm₁ m u j + zonalTerm₂ m u (j + 1) = 0 := by
  have hj2 : 2 * j + 2 ≤ m := by omega
  have hpos : (0 : ℝ) < (d : ℝ) + 2 * m - 2 * j - 4 := by cast_linarith [hd, hj2]
  have hden : 2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j))) hpos.ne'
  have hsub : (d : ℝ) + 2 * m - 2 * ((j + 1 : ℕ) : ℝ) - 2 = (d : ℝ) + 2 * m - 2 * j - 4 := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  simp only [zonalTerm₁, hj, ↓reduceIte, zonalTerm₂, Nat.succ_ne_zero, hsub,
    zonalCoeff, Nat.add_sub_cancel]
  have hc : -(((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ)) /
        (2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4)) *
        zonalCoeff d m j * 2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4) =
      -(zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ)) := by
    field_simp
  simp only [mul_assoc (C _)]
  have hassoc : C (zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ) *
        (‖u‖ ^ 2) ^ (j + 1)) * (linearFormPoly u ^ (m - 2 * (j + 1)) * sqNormPoly d ^ j) +
      C (-(((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ)) /
          (2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4)) * zonalCoeff d m j *
          2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * m - 2 * j - 4) * (‖u‖ ^ 2) ^ (j + 1)) *
        (linearFormPoly u ^ (m - 2 * (j + 1)) * sqNormPoly d ^ j) = 0 := by
    rw [hc, ← add_mul, ← map_add]
    have h0 : zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ) *
          (‖u‖ ^ 2) ^ (j + 1) +
        -(zonalCoeff d m j * ((m - 2 * j : ℕ) : ℝ) * ((m - 2 * j - 1 : ℕ) : ℝ)) *
          (‖u‖ ^ 2) ^ (j + 1) = 0 := by ring
    rw [h0, map_zero, zero_mul]
  simpa only [mul_assoc] using hassoc

private theorem laplacian_zonalHarmonicPoly {d m : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin d)) : IsHarmonic (zonalHarmonicPoly m u) := by
  rw [IsHarmonic, zonalHarmonicPoly, laplacian_sum]
  rw [Finset.sum_congr rfl fun j hj => laplacian_zonalHarmonic_summand u hj,
    Finset.sum_add_distrib, Finset.sum_range_succ (zonalTerm₁ m u),
    Finset.sum_range_succ' (zonalTerm₂ m u)]
  have htail₁ : zonalTerm₁ m u (m / 2) = 0 := by
    simp only [zonalTerm₁, lt_self_iff_false, ↓reduceIte]
  have hhead₂ : zonalTerm₂ m u 0 = 0 := by simp only [zonalTerm₂, ↓reduceIte]
  rw [htail₁, hhead₂, add_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => zonalTerm_cancel hd u (Finset.mem_range.1 hj)

private theorem finite_diff_sub_pow_eq_zero :
    ∀ k m : ℕ, m < k → ∀ x : ℝ,
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (x - j) ^ m = 0
  | 0, _, hm, _ => by omega
  | k + 1, m, hm, x => by
    have hstep : ∀ f : ℕ → ℝ,
        ∑ j ∈ Finset.range (k + 2), (-1 : ℝ) ^ j * (Nat.choose (k + 1) j : ℝ) * f j =
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f j) -
            (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f (j + 1)) := by
      intro f
      rw [Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * (Nat.choose (k + 1) j : ℝ) * f j),
        Finset.sum_range_succ
          (fun j => (-1 : ℝ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) * f (j + 1)),
        Finset.sum_range_succ' (fun j => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f j),
        Finset.sum_range_succ (fun j => (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f (j + 1))]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self]
      have hsplit : ∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℝ) * f (j + 1) =
          (∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * (Nat.choose k (j + 1) : ℝ) * f (j + 1)) -
            (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * f (j + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, add_comm (k.choose j) (k.choose (j + 1)), Nat.cast_add,
          pow_succ]
        ring
      rw [hsplit, pow_succ]
      ring
    rw [hstep (fun j => (x - j) ^ m), ← Finset.sum_sub_distrib]
    have hdiff : ∀ j : ℕ, (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (x - j) ^ m -
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (x - ((j + 1 : ℕ) : ℝ)) ^ m =
        -∑ r ∈ Finset.range m, (Nat.choose m r : ℝ) * (-1 : ℝ) ^ (m - r) *
          ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (x - j) ^ r) := by
      intro j
      have hsub : x - ((j + 1 : ℕ) : ℝ) = (x - j) + (-1 : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hsub, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.sub_self, pow_zero, mul_one]
      have hcancel : (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (x - j) ^ m -
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            ((∑ r ∈ Finset.range m, (x - j) ^ r * (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ)) +
              (x - j) ^ m) =
          -((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
            ∑ r ∈ Finset.range m, (x - j) ^ r * (-1 : ℝ) ^ (m - r) * (Nat.choose m r : ℝ)) := by
        ring
      rw [hcancel, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hdiff, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine neg_eq_zero.2 (Finset.sum_eq_zero fun r hr => ?_)
    have hrk : r < k := by rw [Finset.mem_range] at hr; omega
    simp_rw [← Finset.mul_sum, finite_diff_sub_pow_eq_zero k r hrk x, mul_zero]

private theorem poly_prod_linear (c : ℝ) :
    ∀ n : ℕ, ∃ a : ℕ → ℝ, ∀ y : ℝ,
      (∏ s ∈ Finset.range n, (c + 2 * y + 2 * (s : ℝ))) =
        ∑ m ∈ Finset.range (n + 1), a m * y ^ m
  | 0 => ⟨fun _ => 1, fun _ => by simp only [Finset.range_zero, Finset.prod_empty,
      Finset.sum_range_succ, Finset.sum_empty, zero_add, pow_zero, mul_one]⟩
  | n + 1 => by
    obtain ⟨a, ha⟩ := poly_prod_linear c n
    refine ⟨fun m => (c + 2 * (n : ℝ)) * (if m ≤ n then a m else 0) +
        2 * (if m = 0 then 0 else if m - 1 ≤ n then a (m - 1) else 0), fun y => ?_⟩
    rw [Finset.prod_range_succ, ha y]
    have hsplit : (∑ m ∈ Finset.range (n + 1), a m * y ^ m) * (c + 2 * y + 2 * (n : ℝ)) =
        (∑ m ∈ Finset.range (n + 1), (c + 2 * (n : ℝ)) * a m * y ^ m) +
          (∑ m ∈ Finset.range (n + 1), 2 * a m * y ^ (m + 1)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
    have h1 : ∑ m ∈ Finset.range (n + 2), (c + 2 * (n : ℝ)) * (if m ≤ n then a m else 0) * y ^ m =
        ∑ m ∈ Finset.range (n + 1), (c + 2 * (n : ℝ)) * a m * y ^ m := by
      rw [Finset.sum_range_succ]
      have hlast : ¬ n + 1 ≤ n := by omega
      simp only [hlast, ↓reduceIte, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m hm => by
        rw [ite_eq_left_iff.2 fun h => absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) h]
    have h2 : ∑ m ∈ Finset.range (n + 2),
          2 * (if m = 0 then 0 else if m - 1 ≤ n then a (m - 1) else 0) * y ^ m =
        ∑ m ∈ Finset.range (n + 1), 2 * a m * y ^ (m + 1) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel,
        Nat.succ_ne_zero]
      refine Finset.sum_congr rfl fun m hm => by
        rw [ite_eq_left_iff.2 fun h => absurd (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) h]
    have hadd : ∀ m, ((c + 2 * (n : ℝ)) * (if m ≤ n then a m else 0) +
          2 * (if m = 0 then 0 else if m - 1 ≤ n then a (m - 1) else 0)) * y ^ m =
        (c + 2 * (n : ℝ)) * (if m ≤ n then a m else 0) * y ^ m +
          2 * (if m = 0 then 0 else if m - 1 ≤ n then a (m - 1) else 0) * y ^ m := fun m => by ring
    rw [hsplit, ← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => (hadd m).symm

private theorem sphericalZonalCoeff_step (d m : ℕ) :
    sphericalZonalCoeff d (2 * (m + 1)) 1 =
      (((2 * m + 1 : ℕ) : ℝ) / ((d : ℝ) + 2 * (m : ℝ))) *
        sphericalZonalCoeff d (2 * m) 1 := by
  simp only [sphericalZonalCoeff, even_two, Even.mul_right, ↓reduceIte, one_pow, one_mul,
    Nat.mul_div_right _ zero_lt_two, Finset.prod_range_succ, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, div_mul_div_comm]
  congr 1 <;> ring

private theorem zonal_shifted_prod_step {d k j : ℕ} (hk : 1 ≤ k) (hjk : j + 1 ≤ k) :
    ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
        (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ))) =
      ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4) *
        (∏ s ∈ Finset.range (k - 1),
          ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ) + 2 * (s : ℝ))) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.sub_self, Finset.range_zero, Finset.prod_empty, mul_one,
      Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero, Nat.cast_ofNat]
    ring
  · have hj_lt : j < k := by omega
    have hkpos : k = (k - 1) + 1 := by omega
    have hrk : Finset.range k = Finset.range ((k - 1) + 1) := congrArg Finset.range hkpos
    have hlhs : ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
          (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ))) =
        ∏ s ∈ Finset.range k, ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ) + 2 * (s : ℝ)) := by
      conv_rhs => rw [hrk, Finset.prod_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [Nat.cast_sub hjk, Nat.cast_sub hj_lt.le]
      push_cast
      ring
    have hrhs : ∏ s ∈ Finset.range k, ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ) + 2 * (s : ℝ)) =
        ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4) *
          (∏ s ∈ Finset.range (k - 1),
            ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ) + 2 * (s : ℝ))) := by
      conv_lhs => rw [hrk, Finset.prod_range_succ]
      rw [mul_comm]
      congr 1
      rw [Nat.cast_sub hjk, Nat.cast_sub (by omega : 1 ≤ k)]
      push_cast
      ring
    exact hlhs.trans hrhs

private theorem zonalCoeff_sphericalZonalCoeff_eq_ratio_base {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
        (zonalCoeff d (2 * k) 0 * sphericalZonalCoeff d (2 * (k - 0)) 1) =
      (∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ 0 * (Nat.choose k 0 : ℝ) *
        (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - 0 : ℕ) : ℝ) + 2 * (s : ℝ))) := by
  have h2k : 2 * k - 1 = k + (k - 1) := by omega
  have hprod_split : (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) =
      (∏ s ∈ Finset.range k, ((d : ℝ) + 2 * (s : ℝ))) *
        (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k : ℝ)) + 2 * (s : ℝ))) := by
    rw [h2k, Finset.prod_range_add]
    refine congrArg _ (Finset.prod_congr rfl fun s _ => by rw [Nat.cast_add]; ring)
  have hden : (∏ s ∈ Finset.range k, ((d : ℝ) + 2 * (s : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => by positivity
  simp only [Nat.sub_zero, zonalCoeff, one_mul, sphericalZonalCoeff, even_two,
    Even.mul_right, ↓reduceIte, one_pow, Nat.mul_div_right _ zero_lt_two,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [hprod_split]
  field_simp

private theorem zonalCoeff_sphericalZonalCoeff_eq_ratio {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    ∀ j : ℕ, j ≤ k →
      (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
          (zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1) =
        (∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ)))
  | 0, _ => zonalCoeff_sphericalZonalCoeff_eq_ratio_base hd hk
  | j + 1, hjk => by
    have ih := zonalCoeff_sphericalZonalCoeff_eq_ratio hd hk j (by omega)
    have hj_lt : j < k := by omega
    have hsph_inv : sphericalZonalCoeff d (2 * (k - (j + 1))) 1 =
        (((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) / ((2 * (k - (j + 1)) + 1 : ℕ) : ℝ)) *
          sphericalZonalCoeff d (2 * (k - j)) 1 := by
      have hstep := sphericalZonalCoeff_step d (k - (j + 1))
      rw [show k - (j + 1) + 1 = k - j by omega] at hstep
      have hd_ne : (d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hn_ne : ((2 * (k - (j + 1)) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      rw [hstep]
      field_simp
    have h4k_pos : (0 : ℝ) < (d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4 := by
      have hm4 : 2 * j + 4 ≤ 2 * (2 * k) := by omega
      cast_linarith [hd, hm4]
    have hzc_den : 2 * ((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j))) h4k_pos.ne'
    have h2kj1 : (2 * k - 2 * j - 1 : ℕ) = 2 * (k - (j + 1)) + 1 := by omega
    have h2kj : ((2 * k - 2 * j : ℕ) : ℝ) = 2 * ((k - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hj_lt.le]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose k (j + 1) : ℝ) =
        ((k - j : ℕ) : ℝ) * (Nat.choose k j : ℝ) := by
      exact_mod_cast (mul_comm (k.choose (j + 1)) (j + 1) ▸
        mul_comm (k.choose j) (k - j) ▸ Nat.choose_succ_right_eq k j)
    have hfac_ne : (((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)) h4k_pos.ne'
    refine mul_right_cancel₀ hfac_ne ?_
    have hlhs : (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
          (zonalCoeff d (2 * k) (j + 1) * sphericalZonalCoeff d (2 * (k - (j + 1))) 1) *
          (((j + 1 : ℕ) : ℝ) * ((d : ℝ) + 2 * (2 * k : ℕ) - 2 * j - 4)) =
        -((k - j : ℕ) : ℝ) * ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
          ((∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
            (zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1)) := by
      have hn_ne : ((2 * (k - (j + 1)) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      rw [zonalCoeff, hsph_inv, h2kj1, h2kj]
      field_simp
    rw [hlhs, ih]
    calc
      -((k - j : ℕ) : ℝ) * ((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
          ((∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ j *
            (Nat.choose k j : ℝ) *
            (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ))))
          = (∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ (j + 1) *
              (((k - j : ℕ) : ℝ) * (Nat.choose k j : ℝ)) *
              (((d : ℝ) + 2 * ((k - (j + 1) : ℕ) : ℝ)) *
                (∏ s ∈ Finset.range (k - 1),
                  ((d : ℝ) + 2 * ((k - j : ℕ) : ℝ) + 2 * (s : ℝ)))) := by
            rw [pow_succ]; ring
      _ = _ := by
          rw [← hch, zonal_shifted_prod_step hk hjk]
          ring

private theorem zonal_moment_identity {d k : ℕ} (hd : 0 < d) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
      zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1 = 0 := by
  have hden : (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => by positivity
  refine mul_left_cancel₀ hden ?_
  rw [mul_zero, Finset.mul_sum]
  have hterm : ∑ j ∈ Finset.range (k + 1),
      (∏ s ∈ Finset.range (2 * k - 1), ((d : ℝ) + 2 * (s : ℝ))) *
        (zonalCoeff d (2 * k) j * sphericalZonalCoeff d (2 * (k - j)) 1) =
      (∏ i ∈ Finset.range k, ((2 * i + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
          (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k : ℝ) - j) + 2 * (s : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [zonalCoeff_sphericalZonalCoeff_eq_ratio hd hk j hjk, Nat.cast_sub hjk]
    ring
  rw [hterm]
  obtain ⟨a, ha⟩ := poly_prod_linear (d : ℝ) (k - 1)
  have hsum0 : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
      (∏ s ∈ Finset.range (k - 1), ((d : ℝ) + 2 * ((k : ℝ) - j) + 2 * (s : ℝ))) = 0 := by
    simp_rw [ha, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmk : m < k := by rw [Finset.mem_range] at hm; omega
    have hmul : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (a m * ((k : ℝ) - j) ^ m) =
        a m * ∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * ((k : ℝ) - j) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, finite_diff_sub_pow_eq_zero k m hmk k, mul_zero]
  rw [hsum0, mul_zero]

private theorem eval_zonalHarmonicPoly {d m : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    eval v.ofLp (zonalHarmonicPoly m u) =
      ∑ j ∈ Finset.range (m / 2 + 1),
        zonalCoeff d m j * (‖u‖ ^ 2) ^ j * (‖v‖ ^ 2) ^ j * inner ℝ u v ^ (m - 2 * j) := by
  have heval_L : eval v.ofLp (linearFormPoly u) = inner ℝ u v := by
    simp only [linearFormPoly, map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have heval_Q : eval v.ofLp (sqNormPoly d) = ‖v‖ ^ 2 := by
    simp only [sqNormPoly, map_sum, map_pow, eval_X, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs]
  simp only [zonalHarmonicPoly, map_sum, map_mul, map_pow, eval_C, heval_L, heval_Q]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem sphericalZonalCoeff_scale (d m : ℕ) (r : ℝ) :
    sphericalZonalCoeff d m r = r ^ m * sphericalZonalCoeff d m 1 := by
  by_cases hev : Even m
  · simp only [sphericalZonalCoeff, hev, ↓reduceIte, one_pow, one_mul, mul_div_assoc]
  · simp only [sphericalZonalCoeff, hev, ↓reduceIte, mul_zero]

private theorem zonal_moment_term_simplify {d m : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) {j : ℕ} (hjlt : 2 * (j + 1) ≤ m)
    (hsub : ∑ v ∈ X, inner ℝ u v ^ (m - 2 * (j + 1)) =
      sphericalZonalCoeff d (m - 2 * (j + 1)) r * X.card * ‖u‖ ^ (m - 2 * (j + 1))) :
    zonalCoeff d m (j + 1) * (‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
        (∑ v ∈ X, inner ℝ u v ^ (m - 2 * (j + 1))) =
      zonalCoeff d m (j + 1) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 *
        ((X.card : ℝ) * (r * ‖u‖) ^ m) := by
  rw [hsub, sphericalZonalCoeff_scale]
  have hpow : (‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
        (r ^ (m - 2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1))) = (r * ‖u‖) ^ m := by
    rw [← pow_mul, ← pow_mul, mul_pow]
    calc
      ‖u‖ ^ (2 * (j + 1)) * r ^ (2 * (j + 1)) *
            (r ^ (m - 2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1)))
          = (r ^ (2 * (j + 1)) * r ^ (m - 2 * (j + 1))) *
              (‖u‖ ^ (2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1))) := by ring
      _ = r ^ (2 * (j + 1) + (m - 2 * (j + 1))) *
            ‖u‖ ^ (2 * (j + 1) + (m - 2 * (j + 1))) := by rw [← pow_add, ← pow_add]
      _ = r ^ m * ‖u‖ ^ m := by rw [Nat.add_sub_cancel' hjlt]
  calc
    zonalCoeff d m (j + 1) * (‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
        (r ^ (m - 2 * (j + 1)) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 * X.card *
          ‖u‖ ^ (m - 2 * (j + 1)))
        = zonalCoeff d m (j + 1) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 *
            ((X.card : ℝ) * ((‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
              (r ^ (m - 2 * (j + 1)) * ‖u‖ ^ (m - 2 * (j + 1))))) := by ring
    _ = _ := by rw [hpow]

private theorem zonalMoments_step {d m : ℕ} (hd : 0 < d) (hm1 : 1 ≤ m)
    {X : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hsph : ∀ v ∈ X, ‖v‖ = r)
    (u : EuclideanSpace ℝ (Fin d))
    (hvan : ∑ v ∈ X, eval v.ofLp (zonalHarmonicPoly m u) = 0)
    (hprev : ∀ j ∈ Finset.range (m / 2),
      ∑ v ∈ X, inner ℝ u v ^ (m - 2 * (j + 1)) =
        sphericalZonalCoeff d (m - 2 * (j + 1)) r * X.card * ‖u‖ ^ (m - 2 * (j + 1))) :
    ∑ v ∈ X, inner ℝ u v ^ m = sphericalZonalCoeff d m r * X.card * ‖u‖ ^ m := by
  simp_rw [eval_zonalHarmonicPoly] at hvan
  rw [Finset.sum_comm] at hvan
  have hterm : ∀ j ∈ Finset.range (m / 2 + 1),
      (∑ v ∈ X, zonalCoeff d m j * (‖u‖ ^ 2) ^ j * (‖v‖ ^ 2) ^ j * inner ℝ u v ^ (m - 2 * j)) =
        zonalCoeff d m j * (‖u‖ ^ 2) ^ j * (r ^ 2) ^ j *
          ∑ v ∈ X, inner ℝ u v ^ (m - 2 * j) := fun j _ => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => by rw [hsph v hv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ'] at hvan
  have hz0 : zonalCoeff d m 0 = 1 := rfl
  simp only [Nat.mul_zero, Nat.sub_zero, pow_zero, mul_one, hz0, one_mul] at hvan
  have hbase_rem : ∑ j ∈ Finset.range (m / 2),
      zonalCoeff d m (j + 1) * (‖u‖ ^ 2) ^ (j + 1) * (r ^ 2) ^ (j + 1) *
        (∑ v ∈ X, inner ℝ u v ^ (m - 2 * (j + 1))) =
      ∑ j ∈ Finset.range (m / 2),
        zonalCoeff d m (j + 1) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 *
          ((X.card : ℝ) * (r * ‖u‖) ^ m) :=
    Finset.sum_congr rfl fun j hj =>
      zonal_moment_term_simplify u (by rw [Finset.mem_range] at hj; omega) (hprev j hj)
  rw [hbase_rem] at hvan
  by_cases hev : Even m
  · obtain ⟨k, hk_eq⟩ := hev
    have hk2m : m = 2 * k := by omega
    subst hk2m
    have hk : 1 ≤ k := by omega
    have hk2 : (2 * k) / 2 = k := by omega
    have htail : ∑ j ∈ Finset.range k,
        zonalCoeff d (2 * k) (j + 1) * sphericalZonalCoeff d (2 * k - 2 * (j + 1)) 1 *
          ((X.card : ℝ) * (r * ‖u‖) ^ (2 * k)) =
        -(sphericalZonalCoeff d (2 * k) 1 * ((X.card : ℝ) * (r * ‖u‖) ^ (2 * k))) := by
      have hid := zonal_moment_identity hd hk
      have hz2k : zonalCoeff d (2 * k) 0 = 1 := rfl
      rw [Finset.sum_range_succ', hz2k, one_mul, Nat.sub_zero] at hid
      have hterm_eq : ∑ j ∈ Finset.range k,
          zonalCoeff d (2 * k) (j + 1) * sphericalZonalCoeff d (2 * k - 2 * (j + 1)) 1 =
          ∑ j ∈ Finset.range k,
            zonalCoeff d (2 * k) (j + 1) * sphericalZonalCoeff d (2 * (k - (j + 1))) 1 :=
        Finset.sum_congr rfl fun j _ => by
          rw [show 2 * k - 2 * (j + 1) = 2 * (k - (j + 1)) by omega]
      rw [← Finset.sum_mul, hterm_eq, eq_neg_iff_add_eq_zero.2 hid]
      ring
    rw [hk2, htail] at hvan
    rw [sphericalZonalCoeff_scale]
    rw [mul_pow] at hvan
    linarith
  · have hodd : ∀ j ∈ Finset.range (m / 2),
        sphericalZonalCoeff d (m - 2 * (j + 1)) 1 = 0 := fun j hj => by
      have hjm : 2 * (j + 1) ≤ m := by rw [Finset.mem_range] at hj; omega
      have hne_ev : ¬ Even (m - 2 * (j + 1)) := fun ⟨a, ha⟩ =>
        hev ⟨a + (j + 1), by omega⟩
      simp only [sphericalZonalCoeff, hne_ev, ↓reduceIte]
    have hzero : (∑ j ∈ Finset.range (m / 2),
        zonalCoeff d m (j + 1) * sphericalZonalCoeff d (m - 2 * (j + 1)) 1 *
          ((X.card : ℝ) * (r * ‖u‖) ^ m)) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hodd j hj, mul_zero, zero_mul]
    rw [hzero, zero_add] at hvan
    simp only [sphericalZonalCoeff, hev, ↓reduceIte, zero_mul]
    exact hvan

private theorem zonalMoments_of_isSphericalDesign {d t : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : IsSphericalDesign X t)
    {r : ℝ} (hr : 0 < r) (hsph : ∀ v ∈ X, ‖v‖ = r) :
    ∀ m : ℕ, m ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
      ∑ v ∈ X, inner ℝ u v ^ m = sphericalZonalCoeff d m r * X.card * ‖u‖ ^ m := by
  intro m hm u
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, sphericalZonalCoeff, Even.zero,
        ↓reduceIte, Nat.zero_div, Finset.range_zero, Finset.prod_empty, mul_one,
        div_self one_ne_zero, one_mul]
    · have hd : 0 < d := zero_lt_dim_of_on_sphere hX.1 ⟨r, hr, hsph⟩
      exact zonalMoments_step hd hm1 hsph u
        (hX.2.2 m hm1 hm (zonalHarmonicPoly m u) (zonalHarmonicPoly_isHomogeneous m u)
          (laplacian_zonalHarmonicPoly hd u))
        fun j hj => ih (m - 2 * (j + 1)) (by omega) (by omega) u

end ZonalForward

section MainEquivalence

/-- **Delsarte–Goethals–Seidel zonal-moment characterization** ([DelsarteGoethalsSeidel1977]).
A finite nonempty subset `X` on a positive-radius sphere of radius `r` in `ℝ^d` is a spherical
`t`-design if and only if every `m ≤ t` satisfies the isotropic moment law
`∑ v ∈ X, ⟪u, v⟫^m = sphericalZonalCoeff d m r * |X| * ‖u‖^m` for all `u`. -/
theorem isSphericalDesign_iff_zonalMoments {d t : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty)
    {r : ℝ} (hr : 0 < r) (hsph : ∀ v ∈ X, ‖v‖ = r) :
    IsSphericalDesign X t ↔
      ∀ m : ℕ, m ≤ t → ∀ u : EuclideanSpace ℝ (Fin d),
        ∑ v ∈ X, inner ℝ u v ^ m = sphericalZonalCoeff d m r * X.card * ‖u‖ ^ m :=
  ⟨fun hX => zonalMoments_of_isSphericalDesign hX hr hsph,
   fun hmom => isSphericalDesign_of_zonalMoments hne r hr hsph hmom⟩

/-- **Venkov weighted shell composition** ([Venkov2001]). Any family of finite nonempty shells
`X s` (`s ∈ S`), each a spherical `t`-design on a positive-radius sphere of radius `r s` and
weighted by `w s : ℝ`, satisfies the exact isotropic polynomial moment identity on
`∑ s ∈ S, w s • ∑ v ∈ X s`. -/
theorem IsSphericalDesign.weightedSum_zonalMoment {d t : ℕ} {ι : Type*} (S : Finset ι)
    (X : ι → Finset (EuclideanSpace ℝ (Fin d))) (r w : ι → ℝ)
    (hr : ∀ s ∈ S, 0 < r s) (hsph : ∀ s ∈ S, ∀ v ∈ X s, ‖v‖ = r s)
    (hX : ∀ s ∈ S, IsSphericalDesign (X s) t)
    {m : ℕ} (hm : m ≤ t) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ s ∈ S, w s * (∑ v ∈ X s, inner ℝ u v ^ m) =
      (∑ s ∈ S, w s * (X s).card * sphericalZonalCoeff d m (r s)) * ‖u‖ ^ m := by
  have hterm : ∀ s ∈ S,
      w s * (∑ v ∈ X s, inner ℝ u v ^ m) =
        w s * (X s).card * sphericalZonalCoeff d m (r s) * ‖u‖ ^ m := fun s hs => by
    rw [(isSphericalDesign_iff_zonalMoments (hX s hs).1 (hr s hs) (hsph s hs)).1
      (hX s hs) m hm u]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]

end MainEquivalence

end Cslib.ForMathlib.SphericalDesign
