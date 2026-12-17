/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.Northcott
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.NumberTheory.NumberField.House

import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Projective Weil Heights, Functoriality, Mahler Measure, and Néron–Tate Canonical Heights

Develops classical arithmetic height theory and polynomial Mahler measure inequalities over
Mathlib's `Height`, `MahlerMeasure`, `NumberField`, and `WeierstrassCurve.Affine` APIs:

1. **Projective Weil Height & Northcott (`Projectivization`):** coordinate-ratio and product
   bounds, primitive integer representatives over `ℚ`, and projective Northcott finiteness.
2. **Number Field Functoriality & `absMulHeight₁`:** `Height.mulHeight` degree-scaling under
   `K → L`, field-independence and arithmetic/triangle bounds for `absMulHeight₁`/`absLogHeight₁`,
   and comparisons with `NumberField.house`.
3. **Mahler–Weil Identity, Kronecker, & Bounded-Degree Northcott:** `primitiveMinPoly`,
   `M(primitiveMinPoly α) = absMulHeight₁ α ^ [ℚ(α) : ℚ]`, Kronecker's root-of-unity theorem,
   and bounded-degree algebraic Northcott in characteristic zero.
4. **Mahler Norm Bounds, Gelfond's Lemma, & Liouville:** `l1Norm` API, Mahler `ℓ¹`/sup bounds,
   reciprocal invariance of `mahlerMeasure`, Gelfond's product lemma, and Liouville's inequality.
5. **Tate Telescoping & Néron–Tate Canonical Height:** quadratic canonical height and bilinear
   pairing on any `AddCommGroup` with an approximate parallelogram law, specialized to
   `WeierstrassCurve.Affine.Point` (bounded difference, Cauchy–Schwarz, torsion, Northcott).

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry* [BombieriGubler2006], Ch. 1–2 & 9.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction* [HindrySilverman2000],
  Part B.
* S. Lang, *Fundamentals of Diophantine Geometry* [Lang1983], Ch. 3 & 5.
* K. Mahler, *On Some Inequalities for Polynomials in Several Variables* [Mahler1962], J. London
  Math. Soc. s1-37 (1962), 341–344.
* J. H. Silverman, *The Arithmetic of Elliptic Curves* (2nd ed.) [Silverman2009], Ch. VIII, §9.
-/

public section

noncomputable section

namespace Cslib.AlgebraicGeometry.WeilHeightAndMahlerMeasure

open scoped BigOperators NumberField
open Height Real

private lemma hasFiniteMulSupport_max_one {α : Type*} {f : α → ℝ}
    (hf : f.HasFiniteMulSupport) :
    (fun a => max (f a) 1).HasFiniteMulSupport :=
  hf.subset fun _ ha => by
    simp only [Function.mem_mulSupport, ne_eq] at ha ⊢
    exact fun h => ha (by simp [h])

private lemma hasFiniteMulSupport_max_one_of_zero {K α : Type*} [Zero K] {v : α → K → ℝ}
    (hv0 : ∀ a, v a 0 = 0) (hsup : ∀ x : K, x ≠ 0 → (fun a => v a x).HasFiniteMulSupport)
    (x : K) : (fun a => max (v a x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport, hv0]
  · exact hasFiniteMulSupport_max_one (hsup x hx)

private lemma hasFiniteMulSupport_iSup_of {K α : Type*} [Zero K] {v : α → K → ℝ}
    (hv0 : ∀ a, v a 0 = 0) (hsup : ∀ x : K, x ≠ 0 → (fun a => v a x).HasFiniteMulSupport)
    {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun a => ⨆ i, v a (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hne : Nonempty ι := ⟨i₀⟩
  refine (Set.finite_iUnion fun i : {i // x i ≠ 0} => hsup _ i.prop).subset fun a ha => ?_
  simp only [Function.mem_mulSupport, ne_eq, Set.mem_iUnion, Subtype.exists] at ha ⊢
  by_contra hAll
  push Not at hAll
  apply ha
  refine le_antisymm (ciSup_le fun i => ?_)
    ((hAll i₀ (by simpa only [Pi.zero_apply] using hi₀)).symm.le.trans
      (Finite.le_ciSup (fun j => v a (x j)) i₀))
  rcases eq_or_ne (x i) 0 with h0 | h0
  · rw [h0, hv0]
    exact zero_le_one
  · exact (hAll i h0).le

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (fun r => 1 ≤ r) (fun _ _ ha hb =>
    (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul ha hb zero_le_one (zero_le_one.trans ha))) le_rfl hf

private lemma rpow_pow_inv {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) : (x ^ n) ^ (n : ℝ)⁻¹ = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one]

/-! ### 1. Projective Weil Height Bounds & Projective Northcott -/

section ProjectiveNorthcott

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- Every coordinate ratio `x i / x j` (with `x j ≠ 0`) has multiplicative height at most the
projective height of `x`. -/
theorem mulHeight₁_div_le_mulHeight {ι : Type*} [Finite ι] (x : ι → K) (i : ι) {j : ι}
    (_hj : x j ≠ 0) : Height.mulHeight₁ (x i / x j) ≤ Height.mulHeight x := by
  rw [Height.mulHeight₁_div_eq_mulHeight,
    show ![x i, x j] = x ∘ ![i, j] from funext fun | 0 => rfl | 1 => rfl]
  exact Height.mulHeight_comp_le ![i, j] x

/-- Logarithmic version of `mulHeight₁_div_le_mulHeight`. -/
theorem logHeight₁_div_le_logHeight {ι : Type*} [Finite ι] (x : ι → K) (i : ι) {j : ι}
    (_hj : x j ≠ 0) : Height.logHeight₁ (x i / x j) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight,
    show ![x i, x j] = x ∘ ![i, j] from funext fun | 0 => rfl | 1 => rfl]
  exact Height.logHeight_comp_le ![i, j] x

private lemma hasFiniteMulSupport_max_nonarch (x : K) :
    (fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
      max (v.val x) 1).HasFiniteMulSupport :=
  hasFiniteMulSupport_max_one_of_zero (fun v => v.val.map_zero)
    (fun _ hx => AdmissibleAbsValues.hasFiniteMulSupport hx) x

omit [AdmissibleAbsValues K] in
private lemma iSup_le_prod_max_one (v : AbsoluteValue K ℝ) {ι : Type*} [Fintype ι] (x : ι → K) :
    ⨆ i, v (x i) ≤ ∏ i, max (v (x i)) 1 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  refine ciSup_le fun i => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun k => max (v (x k)) 1) (Finset.mem_univ i)]
  exact le_trans (le_max_left _ _) (le_mul_of_one_le_right
    (zero_le_one.trans (le_max_right _ _)) (one_le_finset_prod _ fun _ _ => le_max_right _ _))

/-- The projective multiplicative height of a tuple is at most the product of the coordinate
multiplicative heights. -/
theorem mulHeight_le_prod_mulHeight₁ {ι : Type*} [Fintype ι] (x : ι → K) :
    Height.mulHeight x ≤ ∏ i, Height.mulHeight₁ (x i) := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  simp only [Height.mulHeight_eq hx, Height.mulHeight₁_eq]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_map_prod, prod_finprod_comm Finset.univ
      (fun i (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) => max (v.val (x i)) 1)
      (fun i _ => hasFiniteMulSupport_max_nonarch (x i))]
  exact mul_le_mul (Multiset.prod_map_le_prod_map₀ _ _
      (fun _ _ => Real.iSup_nonneg_of_nonnegHomClass _ _) fun v _ => by
        simpa only [Finset.prod_apply] using iSup_le_prod_max_one v x)
    (finprod_le_finprod₀
      (hasFiniteMulSupport_iSup_of (v := fun (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) a =>
        v.val a) (fun v => v.val.map_zero) (fun _ h => AdmissibleAbsValues.hasFiniteMulSupport h)
        hx)
      (fun _ => Real.iSup_nonneg_of_nonnegHomClass _ _)
      (((Finset.finite_toSet _).biUnion fun i _ => hasFiniteMulSupport_max_nonarch (x i)).subset
        (Finset.univ.mulSupport_prod _))
      fun v => by simpa only [Finset.prod_apply] using iSup_le_prod_max_one v.val x)
    (finprod_nonneg fun _ => Real.iSup_nonneg_of_nonnegHomClass _ _)
    (Multiset.prod_map_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)

/-- Logarithmic version of `mulHeight_le_prod_mulHeight₁`. -/
theorem logHeight_le_sum_logHeight₁ {ι : Type*} [Fintype ι] (x : ι → K) :
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  simp only [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod fun i _ => Height.mulHeight₁_ne_zero (x i)]
  exact Real.log_le_log (Height.mulHeight_pos x) (mulHeight_le_prod_mulHeight₁ x)

/-- Every point in `Projectivization K (ι → K)` admits a representative with some coordinate equal
to `1` whose every coordinate has multiplicative height at most `P.mulHeight`. -/
theorem exists_normalized_rep_projectivization {ι : Type*} [Finite ι]
    (P : Projectivization K (ι → K)) :
    ∃ (x : ι → K) (hx : x ≠ 0), P = Projectivization.mk K x hx ∧
      (∃ i₀, x i₀ = 1) ∧ ∀ i, Height.mulHeight₁ (x i) ≤ P.mulHeight := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp P.rep_ne_zero
  let u : Kˣ := Units.mk0 (P.rep i₀)⁻¹ (inv_ne_zero (by simpa only [Pi.zero_apply] using hi₀))
  let x : ι → K := u • P.rep
  have hx : x ≠ 0 := smul_ne_zero u.ne_zero P.rep_ne_zero
  have hx1 : x i₀ = 1 := by simp [x, u, show P.rep i₀ ≠ 0 from hi₀]
  refine ⟨x, hx, P.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff K P.rep x
    P.rep_ne_zero hx).2 ⟨u⁻¹, by simp [x]⟩), ⟨i₀, hx1⟩, fun i => ?_⟩
  refine (by rw [hx1, div_one] : Height.mulHeight₁ (x i) = Height.mulHeight₁ (x i / x i₀)).trans_le
    ((mulHeight₁_div_le_mulHeight x i (by simp [hx1])).trans_eq ?_)
  simp only [x, Units.smul_def, Height.mulHeight_smul_eq_mulHeight P.rep u.ne_zero,
    ← Projectivization.mulHeight_mk P.rep_ne_zero, P.mk_rep]

/-- **Projective Northcott Theorem (multiplicative height):** over a field whose `mulHeight₁`
satisfies the Northcott property, only finitely many points in `Projectivization K (ι → K)` have
height at most `B`. -/
theorem finite_projectivization_mulHeight_le {ι : Type*} [Finite ι]
    [Northcott (Height.mulHeight₁ (K := K))] (B : ℝ) :
    {P : Projectivization K (ι → K) | P.mulHeight ≤ B}.Finite := by
  classical
  let _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Set.Subsingleton.finite fun P _ Q _ => False.elim <| P.rep_ne_zero (Subsingleton.elim _ 0)
  have hS : {x : ι → K | ∀ i, Height.mulHeight₁ (x i) ≤ B}.Finite :=
    Set.Finite.pi' fun _ => Northcott.finite_le B
  have hx₀ : (fun _ : ι => (1 : K)) ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary ι, one_ne_zero⟩
  let g : (ι → K) → Projectivization K (ι → K) := fun x =>
    if hx : x = 0 then Projectivization.mk K (fun _ => 1) hx₀ else Projectivization.mk K x hx
  refine (hS.image g).subset fun P hP => ?_
  obtain ⟨x, hx, rfl, -, hle⟩ := exists_normalized_rep_projectivization P
  exact ⟨x, fun i => (hle i).trans hP, by simp [g, hx]⟩

/-- **Projective Northcott Theorem (logarithmic height).** -/
theorem finite_projectivization_logHeight_le {ι : Type*} [Finite ι]
    [Northcott (Height.mulHeight₁ (K := K))] (B : ℝ) :
    {P : Projectivization K (ι → K) | P.logHeight ≤ B}.Finite :=
  (finite_projectivization_mulHeight_le B.exp).subset fun P hP => by
    rw [Set.mem_ofPred_eq, Projectivization.logHeight_eq_log_mulHeight] at hP
    exact Real.le_exp_of_log_le hP

/-- `Projectivization.mulHeight` satisfies `Northcott` whenever `Height.mulHeight₁` does. -/
instance instNorthcottProjectivizationMulHeight {ι : Type*} [Finite ι]
    [Northcott (Height.mulHeight₁ (K := K))] :
    Northcott (Projectivization.mulHeight (K := K) (ι := ι)) where
  finite_le := finite_projectivization_mulHeight_le

/-- `Projectivization.logHeight` satisfies `Northcott` whenever `Height.mulHeight₁` does. -/
instance instNorthcottProjectivizationLogHeight {ι : Type*} [Finite ι]
    [Northcott (Height.mulHeight₁ (K := K))] :
    Northcott (Projectivization.logHeight (K := K) (ι := ι)) where
  finite_le := finite_projectivization_logHeight_le

private lemma rat_clear_denoms {ι : Type*} [Finite ι] (r : ι → ℚ) (hr : r ≠ 0) :
    ∃ (D : ℤ) (y : ι → ℤ), D ≠ 0 ∧ y ≠ 0 ∧ ∀ i, (y i : ℚ) = (D : ℚ) * r i := by
  classical
  let _ := Fintype.ofFinite ι
  let D : ℤ := ∏ i : ι, ((r i).den : ℤ)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Int.natCast_ne_zero.mpr (r i).den_nz
  let y : ι → ℤ := fun i => (r i).num * ∏ j ∈ Finset.univ.erase i, ((r j).den : ℤ)
  have hy_rat (i : ι) : (y i : ℚ) = (D : ℚ) * r i := by
    have hD_eq : (D : ℚ) = ((r i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((r j).den : ℚ) := by
      simp [D, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [y, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den (r i), hD_eq]
    field_simp [Nat.cast_ne_zero.mpr (r i).den_nz]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
  exact ⟨D, y, hD, Function.ne_iff.mpr ⟨i, fun hyi => hi <|
    (mul_eq_zero.mp (by rw [← hy_rat i, show y i = 0 from hyi, Int.cast_zero])).resolve_left
      (Int.cast_ne_zero.mpr hD)⟩, hy_rat⟩

/-- Every point of `Projectivization ℚ (ι → ℚ)` admits a coprime integer representative whose sup
norm equals its projective height. -/
theorem exists_gcd_eq_one_rep_projectivization_rat {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : Projectivization ℚ (ι → ℚ)) :
    ∃ (x : ι → ℤ) (hx : Int.cast ∘ x ≠ (0 : ι → ℚ)),
      Finset.univ.gcd x = 1 ∧ P = Projectivization.mk ℚ (Int.cast ∘ x) hx ∧
        P.mulHeight = ⨆ i, |(x i : ℝ)| := by
  classical
  obtain ⟨D, y, hD, hy_ne, hy_rat⟩ := rat_clear_denoms P.rep P.rep_ne_zero
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  let g : ℤ := Finset.univ.gcd y
  have hg : g ≠ 0 :=
    mt Finset.gcd_eq_zero_iff.mp fun h => hy_ne (funext fun i => h i (Finset.mem_univ i))
  let x : ι → ℤ := fun i => y i / g
  have hx_mul (i : ι) : y i = g * x i :=
    (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  have hgcd : Finset.univ.gcd x = 1 :=
    Finset.extract_gcd' y x ⟨i₀, Finset.mem_univ i₀, hi₀⟩ fun i _ => hx_mul i
  have hx_rat_ne : Int.cast ∘ x ≠ (0 : ι → ℚ) := fun h0 => hy_ne <| funext fun i => by
    have hxi : x i = 0 := Int.cast_injective <| by
      simpa only [Function.comp_apply, Pi.zero_apply, Int.cast_zero] using congrFun h0 i
    rw [Pi.zero_apply, hx_mul i, hxi, mul_zero]
  have hP_eq : P = Projectivization.mk ℚ (Int.cast ∘ x) hx_rat_ne := P.mk_rep.symm.trans
    ((Projectivization.mk_eq_mk_iff ℚ _ P.rep hx_rat_ne P.rep_ne_zero).2
      ⟨Units.mk0 ((D : ℚ) / (g : ℚ))
        (div_ne_zero (Int.cast_ne_zero.mpr hD) (Int.cast_ne_zero.mpr hg)), funext fun i => by
          simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul,
            Function.comp_apply]
          rw [div_mul_eq_mul_div, ← hy_rat i, hx_mul i, Int.cast_mul,
            mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hg)]⟩).symm
  refine ⟨x, hx_rat_ne, hgcd, hP_eq, ?_⟩
  rw [hP_eq, Projectivization.mulHeight_mk hx_rat_ne, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have hsup : ⨆ i, |x i| = |x k₀| :=
    le_antisymm (ciSup_le fun i => hk₀ i (Finset.mem_univ i)) (Finite.le_ciSup (fun j => |x j|) k₀)
  exact le_antisymm
    (by rw [hsup, Int.cast_abs]; exact Finite.le_ciSup (fun j => |(x j : ℝ)|) k₀)
    (ciSup_le fun i => by
      rw [← Int.cast_abs, Int.cast_le]
      exact Finite.le_ciSup (fun j => |x j|) i)

/-- Homogeneous polynomial height upper bound lifted to `Projectivization`. -/
theorem projectivization_mulHeight_eval_le {ι ι' : Type*} [Finite ι] [Finite ι'] {N : ℕ}
    {p : ι' → MvPolynomial ι K} (hp : ∀ j, (p j).IsHomogeneous N) {x : ι → K} (hx : x ≠ 0)
    (hp_ne : (fun j => (p j).eval x) ≠ 0) :
    (Projectivization.mk K (fun j => (p j).eval x) hp_ne).mulHeight ≤
      max (Height.mulHeightBound p) 1 * (Projectivization.mk K x hx).mulHeight ^ N := by
  simpa only [Projectivization.mulHeight_mk] using Height.mulHeight_eval_le hp x

end ProjectiveNorthcott

/-! ### 2. Number Field Extension Functoriality & Absolute Weil Height API -/

section FieldExtensionFunctoriality

open scoped IntermediateField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Classical in
private lemma sum_mult_placesOver_eq_mul_finrank (v : NumberField.InfinitePlace K) :
    ∑ w ∈ Finset.univ.filter (fun w : NumberField.InfinitePlace L =>
        w.comap (algebraMap K L) = v), w.mult =
      v.mult * Module.finrank K L := by
  have hlo (w : NumberField.InfinitePlace L) : w.comap (algebraMap K L) = v ↔ w.LiesOver v :=
    ⟨fun h => ⟨AbsoluteValue.ext fun a => by
      rw [AbsoluteValue.under_apply]
      have heq := congrArg (fun u : NumberField.InfinitePlace K => u a) h
      rwa [NumberField.InfinitePlace.comap_apply] at heq⟩,
      fun h => by have := h; exact NumberField.InfinitePlace.LiesOver.comap_eq w v⟩
  have hS_eq : (Finset.univ.filter fun w : NumberField.InfinitePlace L =>
      w.comap (algebraMap K L) = v) = (v.placesOver L).toFinset := Finset.ext fun w => by
    rw [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨fun h => (hlo w).mp h.2, fun h => ⟨Finset.mem_univ w, (hlo w).mpr h⟩⟩
  rw [Finset.sum_congr rfl fun w hw => show w.mult = v.mult * v.inertiaDeg w from by
      have := (hlo w).mp (Finset.mem_filter.mp hw).2
      let _ := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
      rw [NumberField.InfinitePlace.inertiaDeg_eq_finrank v w,
        NumberField.InfinitePlace.mult_mul_finrank v w],
    ← Finset.mul_sum, hS_eq, NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank K L]

private lemma prod_infinitePlace_algebraMap {ι : Type*} (x : ι → K) :
    (∏ w : NumberField.InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult) =
      (∏ v : NumberField.InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ Module.finrank K L := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun w : NumberField.InfinitePlace L => w.comap (algebraMap K L))
      (fun _ _ => Finset.mem_univ _) (fun w => (⨆ i, w (algebraMap K L (x i))) ^ w.mult),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hconst (w : NumberField.InfinitePlace L) (hw : w ∈ Finset.univ.filter
      (fun w : NumberField.InfinitePlace L => w.comap (algebraMap K L) = v)) :
      (⨆ i, w (algebraMap K L (x i))) ^ w.mult = (⨆ i, v (x i)) ^ w.mult := by
    have heq : ∀ i, w (algebraMap K L (x i)) = v (x i) := fun i => by
      simpa only [NumberField.InfinitePlace.comap_apply] using
        congrArg (fun u : NumberField.InfinitePlace K => u (x i)) (Finset.mem_filter.mp hw).2
    simp_rw [heq]
  rw [Finset.prod_congr rfl hconst, Finset.prod_pow_eq_pow_sum,
    sum_mult_placesOver_eq_mul_finrank v, pow_mul]

private def underHeightOne (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.under (𝓞 K)
  isPrime := w.isPrime.under (𝓞 K)
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 K) w.ne_bot

private def comapFinitePlace (w : NumberField.FinitePlace L) : NumberField.FinitePlace K :=
  NumberField.FinitePlace.equivHeightOneSpectrum.symm
    (underHeightOne (NumberField.FinitePlace.equivHeightOneSpectrum w))

private lemma finitePlace_comap_apply (w : NumberField.FinitePlace L) (a : K) :
    w (algebraMap K L a) =
      (comapFinitePlace (K := K) (L := L) w a) ^
        ((NumberField.FinitePlace.equivHeightOneSpectrum w).asIdeal.ramificationIdx (𝓞 K) *
          (NumberField.FinitePlace.equivHeightOneSpectrum w).asIdeal.inertiaDeg (𝓞 K)) := by
  let wspec := NumberField.FinitePlace.equivHeightOneSpectrum w
  have _ : wspec.asIdeal.LiesOver (underHeightOne (K := K) (L := L) wspec).asIdeal := ⟨rfl⟩
  have heq := NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (K := K) (L := L) (underHeightOne wspec) wspec a
  rwa [NumberField.FinitePlace.equivHeightOneSpectrum.symm_apply_apply w] at heq

private lemma finitePlace_fiber_finrank (v : NumberField.FinitePlace K) :
    ∃ F : Finset (NumberField.FinitePlace L),
      (∀ w, w ∈ F ↔ comapFinitePlace (K := K) (L := L) w = v) ∧
      (∑ w ∈ F,
        (NumberField.FinitePlace.equivHeightOneSpectrum w).asIdeal.ramificationIdx (𝓞 K) *
          (NumberField.FinitePlace.equivHeightOneSpectrum w).asIdeal.inertiaDeg (𝓞 K)) =
        Module.finrank K L := by
  classical
  set eK := NumberField.FinitePlace.equivHeightOneSpectrum (K := K)
  set eL := NumberField.FinitePlace.equivHeightOneSpectrum (K := L)
  have : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  let toPlace : (eK v).asIdeal.primesOver (𝓞 L) → NumberField.FinitePlace L := fun q =>
    eL.symm ⟨q.val, q.prop.1, fun hbot => (eK v).ne_bot <| by
      let _ := q.prop.2
      rw [q.val.over_def (eK v).asIdeal, hbot, Ideal.under_bot]⟩
  have htoPlace_eq (q : (eK v).asIdeal.primesOver (𝓞 L)) : (eL (toPlace q)).asIdeal = q.val :=
    congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (eL.apply_symm_apply _)
  refine ⟨Finset.univ.image toPlace, fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    let _ := q.prop.2
    exact (congrArg eK.symm (IsDedekindDomain.HeightOneSpectrum.ext <| by
      change Ideal.under (𝓞 K) (eL (toPlace q)).asIdeal = (eK v).asIdeal
      rw [htoPlace_eq, (q.val.over_def (eK v).asIdeal).symm])).trans (eK.symm_apply_apply v)
  · exact Finset.mem_image.mpr ⟨⟨(eL w).asIdeal, (eL w).isPrime,
      ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
        (eK.symm.injective (hw.trans (eK.symm_apply_apply v).symm)).symm⟩⟩,
      Finset.mem_univ _, eL.injective (eL.apply_symm_apply _)⟩
  · rw [Finset.sum_image (fun q₁ _ q₂ _ h => Subtype.ext <| by
        simpa only [htoPlace_eq] using congrArg (fun u => (eL u).asIdeal) h),
      Finset.sum_congr rfl fun q _ => by rw [show NumberField.FinitePlace.equivHeightOneSpectrum
        (toPlace q) = eL (toPlace q) from rfl, htoPlace_eq q],
      Ideal.sum_ramification_inertia_eq_finrank]
    exact (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

private lemma iSup_finitePlace_comap {ι : Type*} [Finite ι] (w : NumberField.FinitePlace L)
    (x : ι → K) :
    (⨆ i, w (algebraMap K L (x i))) =
      (⨆ i, comapFinitePlace (K := K) (L := L) w (x i)) ^
        ((NumberField.FinitePlace.equivHeightOneSpectrum w).asIdeal.ramificationIdx (𝓞 K) *
          (NumberField.FinitePlace.equivHeightOneSpectrum w).asIdeal.inertiaDeg (𝓞 K)) := by
  let wspec := NumberField.FinitePlace.equivHeightOneSpectrum w
  let e := wspec.asIdeal.ramificationIdx (𝓞 K) * wspec.asIdeal.inertiaDeg (𝓞 K)
  have _ : wspec.asIdeal.IsPrime := wspec.isPrime
  have he0 : e ≠ 0 := mul_ne_zero
    (Ideal.ramificationIdx_pos (R := 𝓞 K) (S := 𝓞 L) wspec.asIdeal).ne'
    (wspec.asIdeal.inertiaDeg_pos (𝓞 K)).ne'
  rcases isEmpty_or_nonempty ι with _ | _
  · simp only [Real.iSup_of_isEmpty]
    exact (zero_pow he0).symm
  simp_rw [finitePlace_comap_apply (K := K) (L := L) w]
  let f : ι → NNReal := fun i => ⟨comapFinitePlace (K := K) (L := L) w (x i), apply_nonneg _ _⟩
  change (⨆ i, ((f i : ℝ) ^ e)) = (⨆ i, (f i : ℝ)) ^ e
  simp_rw [← NNReal.coe_pow, ← NNReal.coe_iSup]
  norm_cast
  exact ((pow_left_mono e).map_ciSup_of_continuousAt (continuous_pow e).continuousAt
    (Finite.bddAbove_range _)).symm

private lemma prod_finitePlace_algebraMap {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (∏ᶠ w : NumberField.FinitePlace L, ⨆ i, w (algebraMap K L (x i))) =
      (∏ᶠ v : NumberField.FinitePlace K, ⨆ i, v (x i)) ^ Module.finrank K L := by
  classical
  have hsupK : (fun v : NumberField.FinitePlace K => ⨆ i, v (x i)).HasFiniteMulSupport :=
    hasFiniteMulSupport_iSup_of (v := fun (v : NumberField.FinitePlace K) a => v a)
      (fun v => map_zero v) (fun _ h => NumberField.FinitePlace.hasFiniteMulSupport h) hx
  choose fib hfib_mem hfib_sum using fun v : NumberField.FinitePlace K =>
    finitePlace_fiber_finrank (K := K) (L := L) v
  have hT_sub : (Function.mulSupport fun w : NumberField.FinitePlace L =>
      ⨆ i, w (algebraMap K L (x i))) ⊆ (hsupK.toFinset.biUnion fib : Finset _) := fun w hw =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨comapFinitePlace (K := K) (L := L) w,
      hsupK.mem_toFinset.mpr fun hv1 => Function.mem_mulSupport.mp hw <| by
        rw [iSup_finitePlace_comap, show (⨆ i, comapFinitePlace (K := K) (L := L) w (x i)) = 1
          from hv1, one_pow], (hfib_mem _ _).2 rfl⟩)
  rw [finprod_eq_prod_of_mulSupport_subset _ hT_sub, finprod_eq_prod_of_mulSupport_subset _
      (fun _ hv => Finset.mem_coe.mpr (hsupK.mem_toFinset.mpr hv)),
    Finset.prod_biUnion (fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun w h1 h2 =>
      hne (((hfib_mem v₁ w).1 h1).symm.trans ((hfib_mem v₂ w).1 h2))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun w hw => by rw [iSup_finitePlace_comap, (hfib_mem v w).1 hw]),
    Finset.prod_pow_eq_pow_sum, hfib_sum v]

/-- **Extension Formula for Projective Multiplicative Height:** for any finite extension of number
fields `K → L`, lifting a tuple `x : ι → K` raises `mulHeight` to the `[L : K]`-th power. -/
theorem mulHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.mulHeight (fun i => algebraMap K L (x i)) =
      Height.mulHeight x ^ Module.finrank K L := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hxL : (fun i => algebraMap K L (x i)) ≠ 0 :=
    let ⟨i, hi⟩ := Function.ne_iff.mp hx
    Function.ne_iff.mpr ⟨i, by simpa only [ne_eq, Pi.zero_apply, map_eq_zero] using hi⟩
  rw [NumberField.mulHeight_eq hxL, NumberField.mulHeight_eq hx, mul_pow,
    prod_infinitePlace_algebraMap (K := K) (L := L) x,
    prod_finitePlace_algebraMap (K := K) (L := L) hx]

/-- **Extension Formula for Projective Logarithmic Height:** `logHeight` scales by `[L : K]`. -/
theorem logHeight_algebraMap {ι : Type*} [Finite ι] (x : ι → K) :
    Height.logHeight (fun i => algebraMap K L (x i)) =
      Module.finrank K L * Height.logHeight x := by
  simp only [Height.logHeight_eq_log_mulHeight, mulHeight_algebraMap, Real.log_pow]

/-- **Extension Formula for `mulHeight₁`.** -/
theorem mulHeight₁_algebraMap (x : K) :
    Height.mulHeight₁ (algebraMap K L x) = Height.mulHeight₁ x ^ Module.finrank K L := by
  simp only [Height.mulHeight₁_eq_mulHeight]
  rw [show ![algebraMap K L x, (1 : L)] = fun i => algebraMap K L (![x, 1] i) from
    funext fun | 0 => rfl | 1 => (map_one _).symm, mulHeight_algebraMap]

/-- **Extension Formula for `logHeight₁`.** -/
theorem logHeight₁_algebraMap (x : K) :
    Height.logHeight₁ (algebraMap K L x) = Module.finrank K L * Height.logHeight₁ x := by
  simp only [Height.logHeight₁_eq_log_mulHeight₁, mulHeight₁_algebraMap, Real.log_pow]

/-- `NumberField.absMulHeight₁` equals `(Height.mulHeight₁ x) ^ [K : ℚ]⁻¹` for any number field
`K` containing `x`, independently of the choice of ambient field. -/
theorem absMulHeight₁_eq_mulHeight₁_rpow (x : K) :
    NumberField.absMulHeight₁ x = Height.mulHeight₁ x ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  have halg : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  simp only [NumberField.absMulHeight₁, halg, ↓reduceDIte]
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional halg
  have : NumberField ℚ⟮x⟯ := {}
  have hmul : Height.mulHeight₁ x =
      Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) ^ Module.finrank ℚ⟮x⟯ K := by
    rw [← mulHeight₁_algebraMap (L := K), IntermediateField.AdjoinSimple.algebraMap_gen]
  rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul (Height.mulHeight₁_nonneg _),
    ← Module.finrank_mul_finrank ℚ ℚ⟮x⟯ K, Nat.cast_mul, mul_inv,
    mul_comm (Module.finrank ℚ ℚ⟮x⟯ : ℝ)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ⟮x⟯) (M := K))).ne', one_mul]

/-- Logarithmic form of `absMulHeight₁_eq_mulHeight₁_rpow`. -/
theorem absLogHeight₁_eq_logHeight₁_div (x : K) :
    NumberField.absLogHeight₁ x = Height.logHeight₁ x / Module.finrank ℚ K := by
  rw [NumberField.absLogHeight₁, absMulHeight₁_eq_mulHeight₁_rpow,
    Real.log_rpow (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁,
    div_eq_mul_inv, mul_comm]

private lemma absMulHeight₁_eq_of_minpoly_eq {F₁ F₂ : Type*} [Field F₁] [CharZero F₁]
    [Field F₂] [CharZero F₂] {x : F₁} {y : F₂} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y)
    (hmp : minpoly ℚ x = minpoly ℚ y) :
    NumberField.absMulHeight₁ x = NumberField.absMulHeight₁ y := by
  let heqv : ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮y⟯ := (IntermediateField.adjoinRootEquivAdjoin ℚ hx).symm.trans
    ((AdjoinRoot.algEquivOfEq ℚ _ _ hmp).trans (IntermediateField.adjoinRootEquivAdjoin ℚ hy))
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have : FiniteDimensional ℚ ℚ⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy
  have : NumberField ℚ⟮x⟯ := {}
  have : NumberField ℚ⟮y⟯ := {}
  have hgen : heqv (IntermediateField.AdjoinSimple.gen ℚ x) =
      IntermediateField.AdjoinSimple.gen ℚ y := by
    simp only [heqv, AlgEquiv.trans_apply, IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen,
      AdjoinRoot.algEquivOfEq_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  have halg : Height.mulHeight₁ (heqv (IntermediateField.AdjoinSimple.gen ℚ x)) =
      Height.mulHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) := by
    let _ : Algebra ℚ⟮x⟯ ℚ⟮y⟯ := heqv.toRingHom.toAlgebra
    let eLin : ℚ⟮x⟯ ≃ₗ[ℚ⟮x⟯] ℚ⟮y⟯ :=
      { toFun := heqv, invFun := heqv.symm, map_add' := heqv.map_add,
        map_smul' := fun c z => map_mul heqv c z, left_inv := heqv.left_inv,
        right_inv := heqv.right_inv }
    have h1 := mulHeight₁_algebraMap (K := ℚ⟮x⟯) (L := ℚ⟮y⟯)
      (IntermediateField.AdjoinSimple.gen ℚ x)
    rwa [eLin.finrank_eq.symm.trans (Module.finrank_self _), pow_one] at h1
  symm
  simp only [NumberField.absMulHeight₁, hx, hy, ↓reduceDIte, ← hgen, halg,
    heqv.toLinearEquiv.finrank_eq.symm]

/-- `NumberField.absMulHeight₁` is invariant under arbitrary field homomorphisms in char zero. -/
theorem absMulHeight₁_map {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [Field F₂] [CharZero F₂]
    (f : F₁ →+* F₂) (x : F₁) : NumberField.absMulHeight₁ (f x) = NumberField.absMulHeight₁ x := by
  classical
  by_cases hx : IsIntegral ℚ x
  · exact absMulHeight₁_eq_of_minpoly_eq (hx.map f.toRatAlgHom) hx
      (minpoly.algHom_eq f.toRatAlgHom f.toRatAlgHom.injective x)
  · have hfx : ¬ IsIntegral ℚ (f x) := fun h => by
      obtain ⟨p, hp0, hpe⟩ := h.isAlgebraic
      exact hx (IsAlgebraic.isIntegral ⟨p, hp0, f.injective <| by
        change f.toRatAlgHom (Polynomial.aeval x p) = f 0
        rw [← Polynomial.aeval_algHom_apply]
        exact hpe.trans (map_zero f).symm⟩)
    simp [NumberField.absMulHeight₁, hx, hfx]

/-- `NumberField.absMulHeight₁` is invariant along `algebraMap` of char-zero fields. -/
theorem absMulHeight₁_algebraMap {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [Field F₂] [CharZero F₂]
    [Algebra F₁ F₂] (x : F₁) :
    NumberField.absMulHeight₁ (algebraMap F₁ F₂ x) = NumberField.absMulHeight₁ x :=
  absMulHeight₁_map (algebraMap F₁ F₂) x

end FieldExtensionFunctoriality

/-! ### 2b. Arithmetic Properties & House Comparison for `absMulHeight₁` -/

section AbsHeightAPI

open scoped IntermediateField

private lemma absMulHeight₁_eq_mulHeight₁_of_numberField {E K : Type*} [Field E] [NumberField E]
    [Field K] [CharZero K] (f : E →+* K) (z : E) :
    NumberField.absMulHeight₁ (f z) =
      Height.mulHeight₁ z ^ (Module.finrank ℚ E : ℝ)⁻¹ := by
  rw [absMulHeight₁_map f z, absMulHeight₁_eq_mulHeight₁_rpow]

private lemma exists_numberField_pair.{u} {K : Type u} [Field K] [CharZero K]
    {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (f : E →+* K) (x₀ y₀ : E),
      f x₀ = x ∧ f y₀ = y := by
  have : FiniteDimensional ℚ ℚ⟮x, y⟯ := IntermediateField.finiteDimensional_adjoin_pair hx hy
  exact ⟨ℚ⟮x, y⟯, inferInstance, {}, algebraMap ℚ⟮x, y⟯ K,
    ⟨x, IntermediateField.subset_adjoin ℚ {x, y} (by simp)⟩,
    ⟨y, IntermediateField.subset_adjoin ℚ {x, y} (by simp)⟩, rfl, rfl⟩

section CharZero

variable {K : Type*} [Field K] [CharZero K]

@[simp]
theorem absMulHeight₁_ratCast (q : ℚ) :
    NumberField.absMulHeight₁ (q : K) = Height.mulHeight₁ q := by
  simpa only [eq_ratCast, Module.finrank_self, Nat.cast_one, inv_one, Real.rpow_one] using
    absMulHeight₁_eq_mulHeight₁_of_numberField (algebraMap ℚ K) q

@[simp]
theorem absMulHeight₁_zero : NumberField.absMulHeight₁ (0 : K) = 1 := by
  simpa using absMulHeight₁_ratCast (K := K) 0

@[simp]
theorem absMulHeight₁_one : NumberField.absMulHeight₁ (1 : K) = 1 := by
  simpa using absMulHeight₁_ratCast (K := K) 1

theorem absMulHeight₁_natCast (n : ℕ) [NeZero n] : NumberField.absMulHeight₁ (n : K) = n := by
  rw [← Rat.cast_natCast n, absMulHeight₁_ratCast, Rat.mulHeight₁_natCast]

theorem absMulHeight₁_intCast (n : ℤ) : NumberField.absMulHeight₁ (n : K) = max n.natAbs 1 := by
  rw [← Rat.cast_intCast n, absMulHeight₁_ratCast, Rat.mulHeight₁_eq_max,
    Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one]

theorem one_le_absMulHeight₁ (x : K) : 1 ≤ NumberField.absMulHeight₁ x := by
  classical
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [absMulHeight₁_eq_mulHeight₁_of_numberField f z]
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · simp [NumberField.absMulHeight₁, hx]

theorem absMulHeight₁_pos (x : K) : 0 < NumberField.absMulHeight₁ x :=
  lt_of_lt_of_le zero_lt_one (one_le_absMulHeight₁ x)

theorem absMulHeight₁_ne_zero (x : K) : NumberField.absMulHeight₁ x ≠ 0 := (absMulHeight₁_pos x).ne'
theorem absMulHeight₁_nonneg (x : K) : 0 ≤ NumberField.absMulHeight₁ x := (absMulHeight₁_pos x).le
theorem absLogHeight₁_nonneg (x : K) : 0 ≤ NumberField.absLogHeight₁ x :=
  Real.log_nonneg (one_le_absMulHeight₁ x)

theorem absMulHeight₁_neg (x : K) :
    NumberField.absMulHeight₁ (-x) = NumberField.absMulHeight₁ x := by
  classical
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [← map_neg f, absMulHeight₁_eq_mulHeight₁_of_numberField f (-z),
      absMulHeight₁_eq_mulHeight₁_of_numberField f z, Height.mulHeight₁_neg]
  · simp [NumberField.absMulHeight₁, hx,
      show ¬ IsIntegral ℚ (-x) from fun h => hx (by simpa using h.neg)]

theorem absMulHeight₁_inv (x : K) :
    NumberField.absMulHeight₁ x⁻¹ = NumberField.absMulHeight₁ x := by
  classical
  rcases eq_or_ne x 0 with rfl | _
  · simp
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [← map_inv₀ f, absMulHeight₁_eq_mulHeight₁_of_numberField f z⁻¹,
      absMulHeight₁_eq_mulHeight₁_of_numberField f z, Height.mulHeight₁_inv]
  · have hix : ¬ IsIntegral ℚ x⁻¹ := fun h => by
      obtain ⟨E, _, _, f, z, _, hz, _⟩ := exists_numberField_pair h h
      exact hx ((by rw [map_inv₀, hz, inv_inv] : f z⁻¹ = x) ▸
        (Algebra.IsIntegral.isIntegral z⁻¹).map f.toRatAlgHom)
    simp [NumberField.absMulHeight₁, hx, hix]

theorem absMulHeight₁_pow (x : K) (n : ℕ) :
    NumberField.absMulHeight₁ (x ^ n) = NumberField.absMulHeight₁ x ^ n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hx : IsIntegral ℚ x
  · obtain ⟨E, _, _, f, z, _, rfl, _⟩ := exists_numberField_pair hx hx
    rw [← map_pow f, absMulHeight₁_eq_mulHeight₁_of_numberField f (z ^ n),
      absMulHeight₁_eq_mulHeight₁_of_numberField f z, Height.mulHeight₁_pow, ← Real.rpow_natCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (Height.mulHeight₁_nonneg _),
      ← Real.rpow_mul (Height.mulHeight₁_nonneg _), mul_comm]
  · simp [NumberField.absMulHeight₁, hx,
      show ¬ IsIntegral ℚ (x ^ n) from fun h => hx (h.of_pow (Nat.pos_of_ne_zero hn))]

theorem absMulHeight₁_mul_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absMulHeight₁ (x * y) ≤
      NumberField.absMulHeight₁ x * NumberField.absMulHeight₁ y := by
  obtain ⟨E, _, _, f, x₀, y₀, rfl, rfl⟩ := exists_numberField_pair hx hy
  rw [← map_mul f, absMulHeight₁_eq_mulHeight₁_of_numberField f (x₀ * y₀),
    absMulHeight₁_eq_mulHeight₁_of_numberField f x₀,
    absMulHeight₁_eq_mulHeight₁_of_numberField f y₀,
    ← Real.mul_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_nonneg _)]
  exact Real.rpow_le_rpow (Height.mulHeight₁_nonneg _) (Height.mulHeight₁_mul_le x₀ y₀)
    (by positivity)

theorem absMulHeight₁_add_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absMulHeight₁ (x + y) ≤
      2 * NumberField.absMulHeight₁ x * NumberField.absMulHeight₁ y := by
  obtain ⟨E, _, _, f, x₀, y₀, rfl, rfl⟩ := exists_numberField_pair hx hy
  have hbound : Height.mulHeight₁ (x₀ + y₀) ≤
      (2 : ℝ) ^ Module.finrank ℚ E * Height.mulHeight₁ x₀ * Height.mulHeight₁ y₀ := by
    simpa only [NumberField.totalWeight_eq_finrank] using Height.mulHeight₁_add_le x₀ y₀
  rw [← map_add f, absMulHeight₁_eq_mulHeight₁_of_numberField f (x₀ + y₀),
    absMulHeight₁_eq_mulHeight₁_of_numberField f x₀,
    absMulHeight₁_eq_mulHeight₁_of_numberField f y₀]
  refine (Real.rpow_le_rpow (Height.mulHeight₁_nonneg _) hbound (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Height.mulHeight₁_nonneg _),
    Real.mul_rpow (by positivity) (Height.mulHeight₁_nonneg _),
    rpow_pow_inv zero_le_two Module.finrank_pos.ne']

theorem absLogHeight₁_mul_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absLogHeight₁ (x * y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  simp only [NumberField.absLogHeight₁]
  rw [← Real.log_mul (absMulHeight₁_ne_zero x) (absMulHeight₁_ne_zero y)]
  exact Real.log_le_log (absMulHeight₁_pos _) (absMulHeight₁_mul_le hx hy)

theorem absLogHeight₁_add_le {x y : K} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y) :
    NumberField.absLogHeight₁ (x + y) ≤
      Real.log 2 + NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  simp only [NumberField.absLogHeight₁]
  rw [← Real.log_mul two_ne_zero (absMulHeight₁_ne_zero x),
    ← Real.log_mul (mul_ne_zero two_ne_zero (absMulHeight₁_ne_zero x)) (absMulHeight₁_ne_zero y)]
  exact Real.log_le_log (absMulHeight₁_pos _) (absMulHeight₁_add_le hx hy)

end CharZero

section HouseComparison

open NumberField

private lemma finitePlace_norm_le_one_of_int {K : Type*} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (a : 𝓞 K) : v (a : K) ≤ 1 := by
  rw [← v.norm_embedding_eq]
  exact NumberField.FinitePlace.norm_le_one K v.maximalIdeal a

private lemma mulHeight₁_int_eq_prod_infinite {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) :
    Height.mulHeight₁ (a : K) =
      ∏ v : NumberField.InfinitePlace K, max (v (a : K)) 1 ^ v.mult := by
  rw [NumberField.mulHeight₁_eq]
  have hfin : (∏ᶠ v : NumberField.FinitePlace K, max (v (a : K)) 1) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v => max_eq_right (finitePlace_norm_le_one_of_int v a)
  rw [hfin, mul_one]

/-- For an algebraic integer `a : 𝓞 K`, its house is bounded above by its multiplicative Weil
height over `K`. -/
theorem house_le_mulHeight₁ {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) :
    NumberField.house (a : K) ≤ Height.mulHeight₁ (a : K) := by
  classical
  have hnn : Finset.univ.sup' Finset.univ_nonempty (fun φ : K →+* ℂ => ‖φ (a : K)‖₊) ≤
      ⟨Height.mulHeight₁ (a : K), Height.mulHeight₁_nonneg _⟩ :=
    Finset.sup'_le Finset.univ_nonempty _ fun φ _ => by
      change ‖φ (a : K)‖ ≤ Height.mulHeight₁ (a : K)
      let v := NumberField.InfinitePlace.mk φ
      have hmult : 1 ≤ v.mult := by
        by_cases hr : v.IsReal <;> simp [NumberField.InfinitePlace.mult, hr]
      rw [mulHeight₁_int_eq_prod_infinite a, ← Finset.mul_prod_erase Finset.univ
        (fun w : NumberField.InfinitePlace K => max (w (a : K)) 1 ^ w.mult) (Finset.mem_univ v)]
      exact (le_trans (le_max_left _ _) (le_self_pow₀ (le_max_right _ _)
        (zero_lt_one.trans_le hmult).ne')).trans (le_mul_of_one_le_right (by positivity)
          (one_le_finset_prod _ fun _ _ => one_le_pow₀ (le_max_right _ _)))
  rw [NumberField.house_eq_sup']
  exact NNReal.coe_le_coe.mpr hnn

/-- For an algebraic integer `a : 𝓞 K`, its absolute multiplicative Weil height is at most
`max (house a) 1`. -/
theorem absMulHeight₁_le_max_house_one {K : Type*} [Field K] [NumberField K] (a : 𝓞 K) :
    NumberField.absMulHeight₁ (a : K) ≤ max (NumberField.house (a : K)) 1 := by
  rw [absMulHeight₁_eq_mulHeight₁_rpow, mulHeight₁_int_eq_prod_infinite a]
  have hinf (v : NumberField.InfinitePlace K) : v (a : K) ≤ NumberField.house (a : K) := by
    rw [← v.norm_embedding_eq, NumberField.house_eq_sup']
    exact NNReal.coe_le_coe.mpr (Finset.le_sup' (fun φ : K →+* ℂ => ‖φ (a : K)‖₊)
      (Finset.mem_univ v.embedding))
  have hprod : (∏ v : NumberField.InfinitePlace K, max (v (a : K)) 1 ^ v.mult) ≤
      max (NumberField.house (a : K)) 1 ^ Module.finrank ℚ K := by
    calc
      (∏ v : NumberField.InfinitePlace K, max (v (a : K)) 1 ^ v.mult)
          ≤ ∏ v : NumberField.InfinitePlace K, max (NumberField.house (a : K)) 1 ^ v.mult := by
        gcongr with v
        exact hinf v
      _ = max (NumberField.house (a : K)) 1 ^ Module.finrank ℚ K := by
        rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  exact (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity) hprod
    (by positivity)).trans_eq
    (rpow_pow_inv (zero_le_one.trans (le_max_right _ _)) Module.finrank_pos.ne')

end HouseComparison

end AbsHeightAPI

/-! ### 3. Mahler–Weil Identity, Kronecker's Theorem, & Bounded-Degree Northcott -/

section MahlerWeilIdentity

open scoped Polynomial IntermediateField

/-- The primitive integer minimal polynomial of an element `α` over `ℚ`, obtained as the primitive
part of an integer normalization of `minpoly ℚ α`. -/
noncomputable def primitiveMinPoly {K : Type*} [Field K] [CharZero K] (α : K) : ℤ[X] :=
  (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)).primPart

section PrimitiveMinPolyAPI

variable {K : Type*} [Field K] [CharZero K]

theorem primitiveMinPoly_isPrimitive (α : K) : (primitiveMinPoly α).IsPrimitive :=
  Polynomial.isPrimitive_primPart _

theorem primitiveMinPoly_ne_zero (α : K) : primitiveMinPoly α ≠ 0 :=
  Polynomial.primPart_ne_zero _

theorem primitiveMinPoly_leadingCoeff_ne_zero (α : K) : (primitiveMinPoly α).leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (primitiveMinPoly_ne_zero α)

private lemma map_intCast_ne_zero {R : Type*} [Ring R] [CharZero R] {p : ℤ[X]}
    (hp : p ≠ 0) : p.map (Int.castRingHom R) ≠ 0 := by
  intro h
  apply hp
  apply Polynomial.map_injective (f := Int.castRingHom R) Int.cast_injective
  rw [h, Polynomial.map_zero]

theorem aeval_primitiveMinPoly {α : K} (hx : IsIntegral ℚ α) :
    Polynomial.aeval α (primitiveMinPoly α) = 0 := by
  let p₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
  have hp0 : p₀ ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ) (K := ℚ)
      (p := minpoly ℚ α)).not.mpr (minpoly.ne_zero hx)
  exact Polynomial.aeval_primPart_eq_zero hp0 <|
    IsLocalization.integerNormalization_aeval_eq_zero _ (minpoly ℚ α) (minpoly.aeval ℚ α)

theorem primitiveMinPoly_map_rat {α : K} (hx : IsIntegral ℚ α) :
    (primitiveMinPoly α).map (Int.castRingHom ℚ) =
      Polynomial.C ((primitiveMinPoly α).leadingCoeff : ℚ) * minpoly ℚ α := by
  let p₀ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
  obtain ⟨b, -, hb_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  have hp0 : p₀ ≠ 0 := (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ) (K := ℚ)
    (p := minpoly ℚ α)).not.mpr (minpoly.ne_zero hx)
  have hc0 : p₀.content ≠ 0 := fun hc =>
    hp0 (by rw [p₀.eq_C_content_mul_primPart, hc, map_zero, zero_mul])
  have hmap : Polynomial.C (p₀.content : ℚ) * (primitiveMinPoly α).map (Int.castRingHom ℚ) =
      Polynomial.C (b : ℚ) * minpoly ℚ α := by
    have h1 : (Polynomial.C p₀.content * p₀.primPart).map (Int.castRingHom ℚ) =
        p₀.map (algebraMap ℤ ℚ) := by
      rw [← p₀.eq_C_content_mul_primPart]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C] at h1
    change Polynomial.C (p₀.content : ℚ) * (primitiveMinPoly α).map (Int.castRingHom ℚ) =
      p₀.map (algebraMap ℤ ℚ) at h1
    rw [h1, hb_eq, Algebra.smul_def]
    rfl
  have hC : (primitiveMinPoly α).map (Int.castRingHom ℚ) =
      Polynomial.C ((b : ℚ) / (p₀.content : ℚ)) * minpoly ℚ α := by
    have hinv := congrArg (Polynomial.C ((p₀.content : ℚ)⁻¹) * ·) hmap
    rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hc0),
      Polynomial.C_1, one_mul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_eq_div] at hinv
  have hlc : ((primitiveMinPoly α).leadingCoeff : ℚ) = (b : ℚ) / (p₀.content : ℚ) := by
    have h := congrArg Polynomial.leadingCoeff hC
    rwa [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (minpoly.monic hx).leadingCoeff, mul_one] at h
  rwa [hlc]

theorem natDegree_primitiveMinPoly {α : K} (hx : IsIntegral ℚ α) :
    (primitiveMinPoly α).natDegree = (minpoly ℚ α).natDegree := by
  rw [← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective
      (primitiveMinPoly α), primitiveMinPoly_map_rat hx,
    Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr (primitiveMinPoly_leadingCoeff_ne_zero α))]

theorem primitiveMinPoly_irreducible {α : K} (hx : IsIntegral ℚ α) :
    Irreducible (primitiveMinPoly α) := by
  rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (primitiveMinPoly_isPrimitive α), primitiveMinPoly_map_rat hx]
  exact (Associated.irreducible_iff (associated_unit_mul_left _ _ <| Polynomial.isUnit_C.mpr <|
    IsUnit.mk0 _ (Int.cast_ne_zero.mpr (primitiveMinPoly_leadingCoeff_ne_zero α)))).mpr
    (minpoly.irreducible hx)

theorem primitiveMinPoly_coeff_zero_ne_zero {α : K} (hx : IsIntegral ℚ α) (hα : α ≠ 0) :
    (primitiveMinPoly α).coeff 0 ≠ 0 := by
  intro h0
  have hXrat : Polynomial.X ∣ (primitiveMinPoly α).map (Int.castRingHom ℚ) := by
    simpa only [Polynomial.map_X] using
      Polynomial.map_dvd (Int.castRingHom ℚ) (Polynomial.X_dvd_iff.mpr h0)
  rw [primitiveMinPoly_map_rat hx, (Polynomial.isUnit_C.mpr <| IsUnit.mk0 _
    (Int.cast_ne_zero.mpr (primitiveMinPoly_leadingCoeff_ne_zero α))).dvd_mul_left] at hXrat
  have heq : minpoly ℚ α = Polynomial.X :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hx) Polynomial.monic_X <|
      associated_of_dvd_dvd (Polynomial.irreducible_X.dvd_symm (minpoly.irreducible hx) hXrat)
        hXrat
  exact hα <| by simpa using (congrArg (Polynomial.aeval α) heq).symm.trans (minpoly.aeval ℚ α)

end PrimitiveMinPolyAPI

section GaussAndMahlerBridge

private lemma gaussNorm_le_of_coeff_le {R : Type*} [Ring R] (v : AbsoluteValue R ℝ)
    {c B : ℝ} (hB : 0 ≤ B) {p : R[X]} (h : ∀ i, v (p.coeff i) * c ^ i ≤ B) :
    p.gaussNorm v c ≤ B := by
  rw [Polynomial.gaussNorm]
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ => h i
  · exact hB

private lemma gaussNorm_X_sub_C {L : Type*} [Field L] [NumberField L]
    (w : NumberField.FinitePlace L) (r : L) :
    (Polynomial.X - Polynomial.C r).gaussNorm w.val 1 = max (w r) 1 := by
  rw [NumberField.FinitePlace.coe_apply]
  refine le_antisymm (gaussNorm_le_of_coeff_le w.val (zero_le_one.trans (le_max_right _ _)) fun
    | 0 => by rw [one_pow, mul_one, Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub,
        Polynomial.coeff_C_zero, w.val.map_neg]; exact le_max_left _ _
    | 1 => by simp
    | n + 2 => by
      rw [one_pow, mul_one, Polynomial.coeff_sub, Polynomial.coeff_X_of_ne_one (by omega),
        Polynomial.coeff_C_succ, sub_zero, map_zero]
      exact zero_le_one.trans (le_max_right _ _)) (sup_le ?_ ?_)
  · have h0 := (Polynomial.X - Polynomial.C r).le_gaussNorm w.val zero_le_one 0
    rwa [Polynomial.coeff_sub, Polynomial.coeff_X_zero, zero_sub, Polynomial.coeff_C_zero,
      w.val.map_neg, one_pow, mul_one] at h0
  · have h1 := (Polynomial.X - Polynomial.C r).le_gaussNorm w.val zero_le_one 1
    rwa [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero,
      map_one, one_pow, mul_one] at h1

private lemma gaussNorm_primitive_int_eq_one {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive) (w : NumberField.FinitePlace L) :
    (P.map (Int.castRingHom L)).gaussNorm w.val 1 = 1 := by
  refine le_antisymm (gaussNorm_le_of_coeff_le w.val zero_le_one fun i => by
    rw [one_pow, mul_one, Polynomial.coeff_map, eq_intCast]
    exact finitePlace_norm_le_one_of_int w (P.coeff i : 𝓞 L)) ?_
  by_contra hlt
  push Not at hlt
  let d : ℤ := Submodule.IsPrincipal.generator (w.maximalIdeal.asIdeal.under ℤ)
  have hq_span : w.maximalIdeal.asIdeal.under ℤ = Ideal.span {d} :=
    (Submodule.IsPrincipal.span_singleton_generator _).symm
  have hd_dvd (i : ℕ) : d ∣ P.coeff i := (hq_span ▸ Ideal.mem_span_singleton).mp <| by
    rw [Ideal.mem_under, ← NumberField.FinitePlace.norm_lt_one_iff_mem L,
      NumberField.FinitePlace.norm_embedding_eq]
    exact lt_of_le_of_lt (by simpa [NumberField.FinitePlace.coe_apply] using
      (P.map (Int.castRingHom L)).le_gaussNorm w.val zero_le_one i) hlt
  have hcdvd :=
    Polynomial.dvd_content_iff_C_dvd.mpr ((Polynomial.C_dvd_iff_dvd_coeff d P).mpr hd_dvd)
  rw [hP.content_eq_one] at hcdvd
  exact (w.maximalIdeal.isPrime.under ℤ).ne_top <| by
    rw [hq_span, Ideal.span_singleton_eq_top]
    exact isUnit_of_dvd_one hcdvd

private lemma gaussNorm_splitting_eq_one {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive)
    (hsplit : (P.map (Int.castRingHom L)).Splits) (w : NumberField.FinitePlace L) :
    w (P.leadingCoeff : L) *
      ((P.map (Int.castRingHom L)).roots.map fun r => max (w r) 1).prod = 1 := by
  have hna : IsNonarchimedean (w.val : L → ℝ) := fun a b => w.add_le a b
  have hmul (m : Multiset L) :
      (m.map fun r => Polynomial.X - Polynomial.C r).prod.gaussNorm w.val 1 =
        (m.map fun r => max (w r) 1).prod := by
    induction m using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← Polynomial.C_1, Polynomial.gaussNorm_C]
      simp
    | @cons r m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons,
        Polynomial.gaussNorm_mul hna zero_lt_one, gaussNorm_X_sub_C w r, ih]
  have hlc : (P.map (Int.castRingHom L)).leadingCoeff = (P.leadingCoeff : L) := by
    simp [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom L) Int.cast_injective]
  rw [show w (P.leadingCoeff : L) = (Polynomial.C (P.leadingCoeff : L)).gaussNorm w.val 1 from by
      rw [Polynomial.gaussNorm_C (v := w.val)]
      rfl,
    ← hmul, ← Polynomial.gaussNorm_mul hna zero_lt_one, ← hlc, ← hsplit.eq_prod_roots,
    gaussNorm_primitive_int_eq_one hP w]

private lemma prod_finprod_max_finitePlace {L : Type*} [Field L] [NumberField L] (s : Multiset L) :
    (s.map fun r => ∏ᶠ w : NumberField.FinitePlace L, max (w r) 1).prod =
      ∏ᶠ w : NumberField.FinitePlace L, (s.map fun r => max (w r) 1).prod := by
  classical
  have hfin := hasFiniteMulSupport_max_one_of_zero
    (fun w : NumberField.FinitePlace L => map_zero w)
    (fun _ hr => NumberField.FinitePlace.hasFiniteMulSupport hr)
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    have hsup2 : (fun w : NumberField.FinitePlace L =>
        (s.map fun a => max (w a) 1).prod).HasFiniteMulSupport :=
      (s.toFinset.finite_toSet.biUnion fun a _ => hfin a).subset fun w hw => by
        simp only [Function.mem_mulSupport, ne_eq, Set.mem_iUnion] at hw ⊢
        by_contra hAll
        push Not at hAll
        exact hw (Multiset.prod_eq_one fun t ht => by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp ht
          exact hAll a (Multiset.mem_toFinset.mpr ha))
    simp only [Multiset.map_cons, Multiset.prod_cons, ih, finprod_mul_distrib (hfin r) hsup2]

private lemma prod_finset_multiset_prod {L α : Type*} [CommMonoid α] {ι : Type*}
    (s : Finset ι) (m : Multiset L) (f : ι → L → α) :
    (m.map fun r => ∏ v ∈ s, f v r).prod = ∏ v ∈ s, (m.map fun r => f v r).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons r m ih => simp [ih, Finset.prod_mul_distrib]

private lemma prod_infinitePlace_roots_mahler {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hsplit : (P.map (Int.castRingHom L)).Splits) :
    (∏ v : NumberField.InfinitePlace L, v (P.leadingCoeff : L) ^ v.mult) *
      (∏ v : NumberField.InfinitePlace L,
        ((P.map (Int.castRingHom L)).roots.map fun r => max (v r) 1).prod ^ v.mult) =
      ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ^ Module.finrank ℚ L := by
  let PL := P.map (Int.castRingHom L)
  let PC := P.map (Int.castRingHom ℂ)
  have hsingle (v : NumberField.InfinitePlace L) :
      v (P.leadingCoeff : L) * (PL.roots.map fun r => max (v r) 1).prod = PC.mahlerMeasure := by
    have hmap : PL.map v.embedding = PC := by
      simp only [PL, PC, Polynomial.map_map]
      congr 1
      exact RingHom.ext_int _ _
    have hlc : v (P.leadingCoeff : L) = ‖PC.leadingCoeff‖ := by
      simp [← v.norm_embedding_eq, PC,
        Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
    have hprod : (PL.roots.map fun r => max (v r) 1).prod =
        (PC.roots.map fun z => max 1 ‖z‖).prod := by
      rw [← hmap, hsplit.roots_map v.embedding, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by
        rw [← v.norm_embedding_eq, max_comm]
        rfl)
    rw [hlc, hprod, ← Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  rw [← Finset.prod_mul_distrib,
    Finset.prod_congr rfl (fun v _ => by rw [← mul_pow, hsingle v]),
    Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]

private lemma absMulHeight₁_root_primitiveMinPoly {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] {α : K} (hx : IsIntegral ℚ α)
    {r : L} (hr : r ∈ ((primitiveMinPoly α).map (Int.castRingHom L)).roots) :
    NumberField.absMulHeight₁ r = NumberField.absMulHeight₁ α := by
  have hr0 := (Polynomial.mem_roots (map_intCast_ne_zero (primitiveMinPoly_ne_zero α))).mp hr
  have hmin : Polynomial.aeval r (minpoly ℚ α) = 0 := by
    have hmap : (primitiveMinPoly α).map (Int.castRingHom L) =
        ((primitiveMinPoly α).map (Int.castRingHom ℚ)).map (algebraMap ℚ L) := by
      rw [Polynomial.map_map, show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L
        from RingHom.ext_int _ _]
    rw [Polynomial.IsRoot.def, hmap, primitiveMinPoly_map_rat hx, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hr0
    have hr1 := hr0.resolve_left (by simp [primitiveMinPoly_leadingCoeff_ne_zero α])
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact absMulHeight₁_eq_of_minpoly_eq ⟨minpoly ℚ α, minpoly.monic hx, hmin⟩ hx
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hmin (minpoly.monic hx)).symm

private lemma splittingField_primitiveMinPoly_splits {K : Type*} [Field K] [CharZero K]
    {α : K} (hx : IsIntegral ℚ α) :
    ((primitiveMinPoly α).map (Int.castRingHom (minpoly ℚ α).SplittingField)).Splits := by
  have h1 : (primitiveMinPoly α).map (Int.castRingHom (minpoly ℚ α).SplittingField) =
      ((primitiveMinPoly α).map (Int.castRingHom ℚ)).map
        (algebraMap ℚ (minpoly ℚ α).SplittingField) := by
    rw [Polynomial.map_map]
    congr 1
  rw [h1, primitiveMinPoly_map_rat hx, Polynomial.map_mul, Polynomial.map_C]
  exact (Polynomial.SplittingField.splits (minpoly ℚ α)).C_mul _

private lemma prod_roots_mulHeight₁_eq {K L : Type*} [Field K] [CharZero K]
    [Field L] [NumberField L] {α : K} (hx : IsIntegral ℚ α)
    (hsplit : ((primitiveMinPoly α).map (Int.castRingHom L)).Splits) :
    (((primitiveMinPoly α).map (Int.castRingHom L)).roots.map fun r => Height.mulHeight₁ r).prod =
      (NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree) ^ Module.finrank ℚ L := by
  let PL := (primitiveMinPoly α).map (Int.castRingHom L)
  have heach : ∀ r ∈ PL.roots,
      Height.mulHeight₁ r = NumberField.absMulHeight₁ α ^ Module.finrank ℚ L := fun r hr => by
    rw [← absMulHeight₁_root_primitiveMinPoly hx hr, absMulHeight₁_eq_mulHeight₁_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (Height.mulHeight₁_nonneg r),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := L)).ne'),
      Real.rpow_one]
  have hcard : Multiset.card PL.roots = (minpoly ℚ α).natDegree := by
    rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective
      (f := Int.castRingHom L) Int.cast_injective (primitiveMinPoly α),
      natDegree_primitiveMinPoly hx]
  change (PL.roots.map fun r => Height.mulHeight₁ r).prod = _
  rw [Multiset.map_congr rfl heach, Multiset.map_const', Multiset.prod_replicate, hcard,
    ← pow_mul, mul_comm, pow_mul]

private lemma prod_finitePlace_roots_eq_one {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive) (hsplit : (P.map (Int.castRingHom L)).Splits) :
    (∏ᶠ w : NumberField.FinitePlace L, w (P.leadingCoeff : L)) *
      (∏ᶠ w : NumberField.FinitePlace L,
        ((P.map (Int.castRingHom L)).roots.map fun r => max (w r) 1).prod) = 1 := by
  have hlc0 : (P.leadingCoeff : L) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero)
  have hsup2 : (fun w : NumberField.FinitePlace L =>
      ((P.map (Int.castRingHom L)).roots.map fun r => max (w r) 1).prod).HasFiniteMulSupport :=
    (NumberField.FinitePlace.hasFiniteMulSupport hlc0).subset fun w hw => by
      simp only [Function.mem_mulSupport, ne_eq] at hw ⊢
      exact fun hlc1 => hw <| by
        have hg := gaussNorm_splitting_eq_one hP hsplit w
        rwa [hlc1, one_mul] at hg
  rw [← finprod_mul_distrib (NumberField.FinitePlace.hasFiniteMulSupport hlc0) hsup2]
  exact finprod_eq_one_of_forall_eq_one fun w => gaussNorm_splitting_eq_one hP hsplit w

private lemma prod_roots_mulHeight₁_eq_mahler_pow {L : Type*} [Field L] [NumberField L]
    {P : ℤ[X]} (hP : P.IsPrimitive) (hsplit : (P.map (Int.castRingHom L)).Splits) :
    ((P.map (Int.castRingHom L)).roots.map fun r => Height.mulHeight₁ r).prod =
      ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ^ Module.finrank ℚ L := by
  let PL := P.map (Int.castRingHom L)
  have hlc0 : (P.leadingCoeff : L) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero)
  have hinf_fin : (PL.roots.map fun r => Height.mulHeight₁ r).prod =
      (∏ v : NumberField.InfinitePlace L, (PL.roots.map fun r => max (v r) 1).prod ^ v.mult) *
        (∏ᶠ w : NumberField.FinitePlace L, (PL.roots.map fun r => max (w r) 1).prod) := by
    simp_rw [NumberField.mulHeight₁_eq, Multiset.prod_map_mul, prod_finset_multiset_prod,
      prod_finprod_max_finitePlace]
    exact congrArg (· * _) (Finset.prod_congr rfl fun v _ => Multiset.prod_map_pow)
  rw [hinf_fin, ← one_mul (_ * _)]
  conv_lhs =>
    lhs
    rw [← NumberField.prod_abs_eq_one hlc0]
  rw [mul_mul_mul_comm, prod_infinitePlace_roots_mahler hsplit,
    prod_finitePlace_roots_eq_one hP hsplit, mul_one]

end GaussAndMahlerBridge

/-- **Mahler–Weil Identity:** the Mahler measure of the primitive integer minimal polynomial
`primitiveMinPoly α` equals `(NumberField.absMulHeight₁ α) ^ deg(α)`. -/
theorem mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow {K : Type*} [Field K] [CharZero K]
    {α : K} (hx : IsIntegral ℚ α) :
    ((primitiveMinPoly α).map (Int.castRingHom ℂ)).mahlerMeasure =
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree := by
  let L := (minpoly ℚ α).SplittingField
  have : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L (minpoly ℚ α)
  have : NumberField L := {}
  have hsplit := splittingField_primitiveMinPoly_splits hx
  exact (pow_left_inj₀ (Polynomial.mahlerMeasure_nonneg _)
    (pow_nonneg (absMulHeight₁_nonneg α) _) Module.finrank_pos.ne').mp <|
    (prod_roots_mulHeight₁_eq_mahler_pow (primitiveMinPoly_isPrimitive α) hsplit).symm.trans
      (prod_roots_mulHeight₁_eq hx hsplit)

private lemma pow_eq_one_of_absMulHeight₁_eq_one_ne_zero {K : Type*} [Field K] [CharZero K]
    {x : K} (hx : IsIntegral ℚ x) (hx0 : x ≠ 0) (h1 : NumberField.absMulHeight₁ x = 1) :
    ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  let PC := (primitiveMinPoly x).map (Int.castRingHom ℂ)
  have hdeg_pos : 0 < PC.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      natDegree_primitiveMinPoly hx]
    exact minpoly.natDegree_pos hx
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root PC fun hd0 =>
    hdeg_pos.ne' (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0))
  have hz0 : z ≠ 0 := fun hzr => primitiveMinPoly_coeff_zero_ne_zero hx hx0 <| by
    simpa [PC, Polynomial.eval_map, Polynomial.eval₂_at_zero, hzr] using hz
  have hmahler : PC.mahlerMeasure = 1 := by
    rw [mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hx, h1, one_pow]
  obtain ⟨n, hn_pos, hzn⟩ := Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hmahler hz0
    (Polynomial.mem_aroots.mpr ⟨primitiveMinPoly_ne_zero x, by
      rwa [Polynomial.aeval_def, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl,
        ← Polynomial.eval_map]⟩)
  refine ⟨n, hn_pos, ?_⟩
  have hmin : Polynomial.aeval z (minpoly ℚ x) = 0 := by
    have hz' : Polynomial.eval z (((primitiveMinPoly x).map (Int.castRingHom ℚ)).map
        (algebraMap ℚ ℂ)) = 0 := by rwa [Polynomial.map_map]
    rw [primitiveMinPoly_map_rat hx, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hz'
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using
      hz'.resolve_left (by simp [primitiveMinPoly_leadingCoeff_ne_zero x])
  obtain ⟨g, hg⟩ : minpoly ℚ x ∣ (Polynomial.X ^ n - 1 : ℚ[X]) := by
    rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hmin (minpoly.monic hx)]
    exact minpoly.dvd ℚ z (by simp [hzn])
  simpa [sub_eq_zero] using show Polynomial.aeval x (Polynomial.X ^ n - 1 : ℚ[X]) = 0 from by
    simp [hg, minpoly.aeval ℚ x]

/-- **Kronecker's Theorem for `absMulHeight₁`:** an algebraic element of any characteristic-zero
field has absolute multiplicative Weil height `1` if and only if it is `0` or a root of unity. -/
theorem absMulHeight₁_eq_one_iff {K : Type*} [Field K] [CharZero K] {x : K} (hx : IsIntegral ℚ x) :
    NumberField.absMulHeight₁ x = 1 ↔ x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 :=
  ⟨fun h1 => (eq_or_ne x 0).elim Or.inl fun hx0 =>
    Or.inr (pow_eq_one_of_absMulHeight₁_eq_one_ne_zero hx hx0 h1),
  by
    rintro (rfl | ⟨n, hn_pos, hxn⟩)
    · exact absMulHeight₁_zero
    · have hpow : NumberField.absMulHeight₁ x ^ n = 1 := by
        rw [← absMulHeight₁_pow, hxn, absMulHeight₁_one]
      exact (pow_eq_one_iff_of_nonneg (absMulHeight₁_nonneg x) hn_pos.ne').mp hpow⟩

/-- Kronecker's theorem specialized to algebraic extensions of `ℚ`. -/
theorem absMulHeight₁_eq_one_iff_of_isAlgebraic {K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (x : K) :
    NumberField.absMulHeight₁ x = 1 ↔ x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 :=
  absMulHeight₁_eq_one_iff (Algebra.IsIntegral.isIntegral x)

/-- Logarithmic Kronecker characterization: `absLogHeight₁ x = 0` iff `x = 0` or `x` is a root of
unity (for algebraic elements). -/
theorem absLogHeight₁_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    {x : K} (hx : IsIntegral ℚ x) :
    NumberField.absLogHeight₁ x = 0 ↔ x = 0 ∨ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  rw [NumberField.absLogHeight₁, Real.log_eq_zero,
    ← absMulHeight₁_eq_one_iff hx]
  exact ⟨fun h => h.resolve_left (absMulHeight₁_ne_zero x) |>.resolve_right
    (fun hneg => (by linarith [one_le_absMulHeight₁ x] : False)), fun h => Or.inr (Or.inl h)⟩

/-- **Bounded-Degree Northcott Theorem:** in any characteristic-zero field, there are only
finitely many algebraic elements of bounded degree over `ℚ` and bounded absolute height. -/
theorem finite_absMulHeight₁_le_of_natDegree_le {K : Type*} [Field K] [CharZero K]
    (D : ℕ) (B : ℝ) :
    {x : K | IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧
      NumberField.absMulHeight₁ x ≤ B}.Finite := by
  classical
  let B' : NNReal := ⟨max B 1, zero_le_one.trans (le_max_right _ _)⟩
  let S : Set ℤ[X] := {p : ℤ[X] | p.natDegree ≤ D ∧
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (B' : ℝ) ^ D}
  have hS : S.Finite := (Polynomial.finite_mahlerMeasure_le D (B' ^ D)).subset fun p hp => by
    simpa [S, NNReal.coe_pow] using hp
  have hU : (⋃ p ∈ S \ {0}, {x : K | Polynomial.aeval x p = 0}).Finite :=
    (hS.subset Set.sdiff_subset).biUnion fun p hp =>
      (p.map (Int.castRingHom K)).roots.toFinset.finite_toSet.subset fun x hx => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots (map_intCast_ne_zero hp.2), Polynomial.IsRoot.def]
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx
  refine hU.subset fun x ⟨hx_int, hdeg, hB⟩ =>
    Set.mem_iUnion₂.mpr ⟨primitiveMinPoly x, ⟨⟨?_, ?_⟩, primitiveMinPoly_ne_zero x⟩,
      aeval_primitiveMinPoly hx_int⟩
  · rwa [natDegree_primitiveMinPoly hx_int]
  · rw [mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hx_int]
    exact (pow_le_pow_left₀ (absMulHeight₁_nonneg x) (hB.trans (le_max_left _ _)) _).trans
      (pow_le_pow_right₀ (le_max_right B 1) hdeg)

/-- Logarithmic form of the bounded-degree Northcott theorem. -/
theorem finite_absLogHeight₁_le_of_natDegree_le {K : Type*} [Field K] [CharZero K]
    (D : ℕ) (B : ℝ) :
    {x : K | IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧
      NumberField.absLogHeight₁ x ≤ B}.Finite :=
  (finite_absMulHeight₁_le_of_natDegree_le D (Real.exp B)).subset fun _ ⟨hx, hd, hB⟩ =>
    ⟨hx, hd, Real.le_exp_of_log_le hB⟩

end MahlerWeilIdentity

/-! ### 4. Mahler Norm Bounds, Gelfond's Lemma, & Liouville's Inequality -/

section MahlerNormsGelfondLiouville

open scoped Polynomial

/-- The `ℓ¹` coefficient norm (length) of a polynomial over a seminormed ring, defined as
`∑ i, ‖p.coeff i‖`. -/
def l1Norm {A : Type*} [SeminormedRing A] (p : A[X]) : ℝ :=
  p.sum fun _ a => ‖a‖

section L1NormAPI

variable {A : Type*} [SeminormedRing A]

@[simp]
theorem l1Norm_zero : l1Norm (0 : A[X]) = 0 := by simp [l1Norm]

theorem l1Norm_nonneg (p : A[X]) : 0 ≤ l1Norm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem l1Norm_eq_sum_range (p : A[X]) :
    l1Norm p = ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ := by
  rw [l1Norm, Polynomial.sum_over_range' p (fun _ => norm_zero) (p.natDegree + 1)
    (Nat.lt_succ_self _)]

theorem l1Norm_add_le (p q : A[X]) : l1Norm (p + q) ≤ l1Norm p + l1Norm q := by
  let N := max p.natDegree q.natDegree + 1
  have hsum (r : A[X]) (hr : r.natDegree < N) : l1Norm r = ∑ i ∈ Finset.range N, ‖r.coeff i‖ :=
    Polynomial.sum_over_range' r (fun _ => norm_zero) N hr
  rw [hsum p (Nat.lt_succ_of_le (le_max_left _ _)), hsum q (Nat.lt_succ_of_le (le_max_right _ _)),
    hsum (p + q) (Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

theorem supNorm_le_l1Norm (p : A[X]) : p.supNorm ≤ l1Norm p := by
  obtain ⟨i, hi⟩ := p.exists_eq_supNorm
  rw [hi, l1Norm_eq_sum_range]
  by_cases hmem : i ∈ Finset.range (p.natDegree + 1)
  · exact Finset.single_le_sum (fun j _ => norm_nonneg (p.coeff j)) hmem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range, not_lt] using hmem),
      norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem l1Norm_le_natDegree_add_one_mul_supNorm (p : A[X]) :
    l1Norm p ≤ (p.natDegree + 1 : ℝ) * p.supNorm := by
  rw [l1Norm_eq_sum_range]
  exact (Finset.sum_le_sum fun i _ => p.le_supNorm i).trans_eq (by simp [Finset.sum_const])

end L1NormAPI

theorem mahlerMeasure_le_l1Norm (p : ℂ[X]) : p.mahlerMeasure ≤ l1Norm p :=
  p.mahlerMeasure_le_sum_norm_coeff

/-- **Mahler's Coefficient `ℓ¹` Bound:** `l1Norm p ≤ 2 ^ p.natDegree * p.mahlerMeasure`. -/
theorem l1Norm_le_two_pow_mul_mahlerMeasure (p : ℂ[X]) :
    l1Norm p ≤ 2 ^ p.natDegree * p.mahlerMeasure := by
  rw [l1Norm_eq_sum_range]
  refine (Finset.sum_le_sum fun i _ => p.norm_coeff_le_choose_mul_mahlerMeasure i).trans_eq ?_
  rw [← Finset.sum_mul]
  norm_cast
  rw [Nat.sum_range_choose]

/-- Sup-norm bound by Mahler measure (`2 ^ deg p * M(p)`). -/
theorem supNorm_le_two_pow_mul_mahlerMeasure (p : ℂ[X]) :
    p.supNorm ≤ 2 ^ p.natDegree * p.mahlerMeasure :=
  (supNorm_le_l1Norm p).trans (l1Norm_le_two_pow_mul_mahlerMeasure p)

/-- **Reciprocal Polynomial Invariance:** the Mahler measure of `p.reverse` equals
`p.mahlerMeasure`. -/
theorem mahlerMeasure_reverse (p : ℂ[X]) : p.reverse.mahlerMeasure = p.mahlerMeasure := by
  by_cases hp : p = 0
  · simp [hp]
  have hnorm_rev (θ : ℝ) : ‖p.reverse.eval (circleMap 0 1 (-θ))‖ = ‖p.eval (circleMap 0 1 θ)‖ := by
    let _ : Invertible (circleMap 0 1 θ) :=
      invertibleOfNonzero (by simp [circleMap, Complex.exp_ne_zero])
    simpa [Polynomial.eval₂_id, show ‖circleMap 0 1 θ‖ = 1 by simp [norm_circleMap_zero],
      show (circleMap 0 1 θ)⁻¹ = circleMap 0 1 (-θ) by simp [circleMap, Complex.exp_neg]] using
      congrArg norm (Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (circleMap 0 1 θ) p)
  have hper : Function.Periodic (fun θ => Real.log ‖p.eval (circleMap 0 1 θ)‖) (2 * Real.pi) :=
    fun θ => by simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
  have hcomp := (intervalIntegral.integral_comp_neg
    (fun θ => Real.log ‖p.reverse.eval (circleMap 0 1 θ)‖) (a := -(2 * Real.pi)) (b := 0)).symm
  rw [neg_neg, neg_zero] at hcomp
  rw [Polynomial.mahlerMeasure_def_of_ne_zero (mt Polynomial.reverse_eq_zero.mp hp),
    Polynomial.mahlerMeasure_def_of_ne_zero hp, hcomp,
    intervalIntegral.integral_congr fun θ _ => by rw [hnorm_rev θ]]
  simpa using hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0

/-- **Gelfond's Lemma (`ℓ¹`-norm):**
`l1Norm p * l1Norm q ≤ 2 ^ (p.natDegree + q.natDegree) * l1Norm (p * q)`. -/
theorem gelfond_l1Norm_mul (p q : ℂ[X]) :
    l1Norm p * l1Norm q ≤ 2 ^ (p.natDegree + q.natDegree) * l1Norm (p * q) := by
  refine (mul_le_mul (l1Norm_le_two_pow_mul_mahlerMeasure p)
    (l1Norm_le_two_pow_mul_mahlerMeasure q) (l1Norm_nonneg q)
    (mul_nonneg (by positivity) (Polynomial.mahlerMeasure_nonneg p))).trans ?_
  rw [show (2 ^ p.natDegree * p.mahlerMeasure) * (2 ^ q.natDegree * q.mahlerMeasure) =
      2 ^ (p.natDegree + q.natDegree) * (p * q).mahlerMeasure by
    rw [Polynomial.mahlerMeasure_mul, pow_add]
    ring]
  gcongr
  exact mahlerMeasure_le_l1Norm _

/-- **Gelfond's Lemma (sup-norm):**
`p.supNorm * q.supNorm ≤ 2 ^ (p.natDegree + q.natDegree) * l1Norm (p * q)`. -/
theorem gelfond_supNorm_mul (p q : ℂ[X]) :
    p.supNorm * q.supNorm ≤ 2 ^ (p.natDegree + q.natDegree) * l1Norm (p * q) :=
  (mul_le_mul (supNorm_le_l1Norm p) (supNorm_le_l1Norm q) q.supNorm_nonneg (l1Norm_nonneg p)).trans
    (gelfond_l1Norm_mul p q)

/-- **Gelfond's Lemma over `ℤ[X]`:** coefficient-length inequality for integer polynomials. -/
theorem gelfond_l1Norm_mul_int (p q : ℤ[X]) :
    l1Norm (p.map (Int.castRingHom ℂ)) * l1Norm (q.map (Int.castRingHom ℂ)) ≤
      2 ^ (p.natDegree + q.natDegree) * l1Norm ((p * q).map (Int.castRingHom ℂ)) := by
  have hp := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective p
  have hq := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective q
  rw [← hp, ← hq, Polynomial.map_mul]
  exact gelfond_l1Norm_mul _ _

/-- **Integer Polynomial Evaluation Lower Bound:** if `p : ℤ[X]` does not vanish at `q : ℚ`, then
`q.den ^ p.natDegree * ‖p(q)‖ ≥ 1`. -/
theorem abs_eval_intPoly_ge (p : ℤ[X]) (q : ℚ)
    (hq : Polynomial.eval q (p.map (Int.castRingHom ℚ)) ≠ 0) :
    1 ≤ (q.den : ℝ) ^ p.natDegree * ‖(p.map (Int.castRingHom ℂ)).eval (q : ℂ)‖ := by
  let d := p.natDegree
  let m : ℤ := ∑ i ∈ Finset.range (d + 1), p.coeff i * q.num ^ i * (q.den : ℤ) ^ (d - i)
  have hm_rat : (m : ℚ) = (q.den : ℚ) ^ d * Polynomial.eval q (p.map (Int.castRingHom ℚ)) := by
    rw [Polynomial.eval_eq_sum_range' (p := p.map (Int.castRingHom ℚ))
        (Nat.lt_succ_of_le Polynomial.natDegree_map_le), Finset.mul_sum]
    push_cast [m]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hqi : q ^ i = (q.num : ℚ) ^ i / (q.den : ℚ) ^ i := by rw [← div_pow, Rat.num_div_den]
    simp only [Polynomial.coeff_map, eq_intCast]
    rw [hqi, ← pow_sub_mul_pow (q.den : ℚ) hid]
    field_simp [Nat.cast_ne_zero.mpr q.den_nz]
  have hm0 : m ≠ 0 := fun h0 => (mul_eq_zero.mp (by simpa [h0] using hm_rat.symm)).elim
    (fun hd => pow_ne_zero d (Nat.cast_ne_zero.mpr q.den_nz) hd) hq
  have hmc : (m : ℂ) = (q.den : ℂ) ^ d * (p.map (Int.castRingHom ℂ)).eval (q : ℂ) := by
    have hm_rat' := congrArg (algebraMap ℚ ℂ) hm_rat
    rwa [map_mul, map_pow, map_natCast, map_intCast, Polynomial.eval_map, Polynomial.hom_eval₂,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
        RingHom.ext_int _ _, ← Polynomial.eval_map] at hm_rat'
  refine (by exact_mod_cast Int.one_le_abs hm0 : (1 : ℝ) ≤ |(m : ℝ)|).trans_eq ?_
  rw [← Complex.norm_intCast m, hmc, norm_mul, norm_pow, Complex.norm_natCast]

private lemma eval_primitiveMinPoly_rat_ne_zero {α : ℂ} (hx : IsIntegral ℚ α)
    {q : ℚ} (hq : (q : ℂ) ≠ α) :
    Polynomial.eval q ((primitiveMinPoly α).map (Int.castRingHom ℚ)) ≠ 0 := fun hev => by
  rw [primitiveMinPoly_map_rat hx, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at hev
  have hdvd : Polynomial.X - Polynomial.C q ∣ minpoly ℚ α := Polynomial.dvd_iff_isRoot.mpr
    (hev.resolve_left (Int.cast_ne_zero.mpr (primitiveMinPoly_leadingCoeff_ne_zero α)))
  have heq : minpoly ℚ α = Polynomial.X - Polynomial.C q :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hx) (Polynomial.monic_X_sub_C q) <|
      associated_of_dvd_dvd ((Polynomial.irreducible_X_sub_C q).dvd_symm (minpoly.irreducible hx)
        hdvd) hdvd
  have hsub : α - (q : ℂ) = 0 := by
    simpa using (congrArg (Polynomial.aeval α) heq).symm.trans (minpoly.aeval ℚ α)
  exact hq (sub_eq_zero.mp hsub).symm

private lemma norm_sub_root_le_of_dist_le_one {α : ℂ} {q : ℚ}
    (hclose : ‖(q : ℂ) - α‖ ≤ 1) (β : ℂ) : ‖(q : ℂ) - β‖ ≤ (2 + ‖α‖) * max 1 ‖β‖ := by
  have hqβ : ‖(q : ℂ) - β‖ ≤ (1 + ‖α‖) + ‖β‖ := by
    rw [show (q : ℂ) - β = ((q : ℂ) - α) - (β - α) by ring]
    exact (norm_sub_le _ _).trans (by linarith [norm_sub_le β α])
  rcases le_total ‖β‖ 1 with hβ1 | h1β
  · rw [max_eq_left hβ1, mul_one]
    linarith
  · rw [max_eq_right h1β]
    nlinarith [norm_nonneg α]

private lemma norm_eval_primitiveMinPoly_le {α : ℂ} (hx : IsIntegral ℚ α)
    {q : ℚ} (hclose : ‖(q : ℂ) - α‖ ≤ 1) :
    ‖((primitiveMinPoly α).map (Int.castRingHom ℂ)).eval (q : ℂ)‖ ≤
      ‖(q : ℂ) - α‖ * (2 + ‖α‖) ^ ((minpoly ℚ α).natDegree - 1) *
        NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree := by
  let PC := (primitiveMinPoly α).map (Int.castRingHom ℂ)
  let d := (minpoly ℚ α).natDegree
  have hsplit : PC.Splits := IsAlgClosed.splits PC
  have hmem : α ∈ PC.roots := by
    rw [Polynomial.mem_roots (map_intCast_ne_zero (primitiveMinPoly_ne_zero α)),
      Polynomial.IsRoot.def]
    simpa [PC, Polynomial.aeval_def, Polynomial.eval_map] using aeval_primitiveMinPoly hx
  let R' := PC.roots.erase α
  have hroots_eq : PC.roots = α ::ₘ R' := (Multiset.cons_erase hmem).symm
  have hcard : Multiset.card R' = d - 1 := by
    rw [Multiset.card_erase_of_mem hmem, ← hsplit.natDegree_eq_card_roots,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      natDegree_primitiveMinPoly hx, Nat.pred_eq_sub_one]
  have heval : ‖PC.eval (q : ℂ)‖ =
      ‖(q : ℂ) - α‖ * ((R'.map fun β => ‖(q : ℂ) - β‖).prod * ‖PC.leadingCoeff‖) := by
    conv_lhs => rw [hsplit.eq_prod_roots, hroots_eq]
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      mul_left_comm, mul_comm]
  have hR'_prod : (R'.map fun β => ‖(q : ℂ) - β‖).prod ≤
      (2 + ‖α‖) ^ (d - 1) * (R'.map fun β => max 1 ‖β‖).prod :=
    (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
      fun β _ => norm_sub_root_le_of_dist_le_one hclose β).trans_eq <| by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard]
  have hmahler_R' : ‖PC.leadingCoeff‖ * (R'.map fun β => max 1 ‖β‖).prod ≤
      NumberField.absMulHeight₁ α ^ d := by
    refine (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (Multiset.prod_map_nonneg fun _ _ => by positivity) (le_max_left 1 ‖α‖))
      (norm_nonneg _)).trans_eq ?_
    rw [← Multiset.prod_cons, ← Multiset.map_cons (fun β => max 1 ‖β‖) α R', ← hroots_eq,
      ← Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots PC,
      mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hx]
  have hstep : ‖(q : ℂ) - α‖ * ((R'.map fun β => ‖(q : ℂ) - β‖).prod * ‖PC.leadingCoeff‖) ≤
      (‖(q : ℂ) - α‖ * (2 + ‖α‖) ^ (d - 1)) *
        (‖PC.leadingCoeff‖ * (R'.map fun β => max 1 ‖β‖).prod) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR'_prod (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring)
  rw [heval]
  exact hstep.trans (mul_le_mul_of_nonneg_left hmahler_R' (by positivity))

/-- **Liouville's Inequality:** any algebraic complex number `α` of degree `d` satisfies a uniform
lower bound on `‖q - α‖` for all rational numbers `q ≠ α`. -/
theorem liouville_inequality {α : ℂ} (hx : IsIntegral ℚ α) (q : ℚ) (hq : (q : ℂ) ≠ α) :
    (1 : ℝ) / ((2 + ‖α‖) ^ ((minpoly ℚ α).natDegree - 1) *
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree *
      (q.den : ℝ) ^ (minpoly ℚ α).natDegree) ≤ ‖(q : ℂ) - α‖ := by
  let d := (minpoly ℚ α).natDegree
  have hA : 1 ≤ (2 + ‖α‖) ^ (d - 1) := one_le_pow₀ (by linarith [norm_nonneg α])
  have hB : 1 ≤ NumberField.absMulHeight₁ α ^ d := one_le_pow₀ (one_le_absMulHeight₁ α)
  have hC1 : 1 ≤ (2 + ‖α‖) ^ (d - 1) * NumberField.absMulHeight₁ α ^ d * (q.den : ℝ) ^ d := by
    have hC : 1 ≤ (q.den : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast q.den_pos)
    nlinarith [mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hB)]
  rw [div_le_iff₀ (zero_lt_one.trans_le hC1)]
  rcases le_or_gt 1 ‖(q : ℂ) - α‖ with hfar | hclose
  · exact (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul hfar hC1 zero_le_one (norm_nonneg _))
  · have hlow :=
      abs_eval_intPoly_ge (primitiveMinPoly α) q (eval_primitiveMinPoly_rat_ne_zero hx hq)
    rw [natDegree_primitiveMinPoly hx] at hlow
    refine hlow.trans ((mul_le_mul_of_nonneg_left (norm_eval_primitiveMinPoly_le hx hclose.le)
      (by positivity)).trans_eq (by ring))

/-- **Real Liouville Inequality:** specialization of `liouville_inequality` to real algebraic
numbers `α : ℝ`. -/
theorem liouville_real_inequality {α : ℝ} (hx : IsIntegral ℚ α) (q : ℚ) (hq : (q : ℝ) ≠ α) :
    (1 : ℝ) / ((2 + |α|) ^ ((minpoly ℚ α).natDegree - 1) *
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree *
      (q.den : ℝ) ^ (minpoly ℚ α).natDegree) ≤ |(q : ℝ) - α| := by
  have hxc : IsIntegral ℚ (α : ℂ) := hx.map Complex.ofRealHom.toRatAlgHom
  have hmp : minpoly ℚ (α : ℂ) = minpoly ℚ α :=
    minpoly.algHom_eq Complex.ofRealHom.toRatAlgHom Complex.ofReal_injective α
  have habs : NumberField.absMulHeight₁ (α : ℂ) = NumberField.absMulHeight₁ α :=
    absMulHeight₁_map Complex.ofRealHom α
  have h := liouville_inequality hxc q fun hc => hq (by simpa using congrArg Complex.re hc)
  simpa only [hmp, habs, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_ratCast,
    ← Complex.ofReal_sub] using h

end MahlerNormsGelfondLiouville

/-! ### 5. Tate Telescoping & Néron–Tate Canonical Height -/

section TateCanonicalHeight

open Filter

/-- The canonical height constructed via Tate's telescoping limit from a height function
`h : A → ℝ` on an additive commutative group: `ĥ(P) = lim_{n → ∞} h(2^n • P) / 4^n`. -/
noncomputable def tateHeight {A : Type*} [AddCommGroup A] (h : A → ℝ) (P : A) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => h ((2 ^ n) • P) / 4 ^ n

/-- The canonical Néron–Tate bilinear pairing attached to `tateHeight`:
`⟨P, Q⟩ = (ĥ(P + Q) - ĥ(P) - ĥ(Q)) / 2`. -/
noncomputable def tatePairing {A : Type*} [AddCommGroup A] (h : A → ℝ) (P Q : A) : ℝ :=
  (tateHeight h (P + Q) - tateHeight h P - tateHeight h Q) / 2

section GeneralTate

variable {A : Type*} [AddCommGroup A] {h : A → ℝ} {C : ℝ}
  (hC : ∀ P Q : A, |h (P + Q) + h (P - Q) - 2 * (h P + h Q)| ≤ C)

include hC

private lemma tateHeight_doubling_diff (P : A) :
    |h (2 • P) - 4 * h P| ≤ C + |h 0| := by
  have h1 := hC P P
  rw [← two_nsmul P, sub_self] at h1
  rw [show h (2 • P) - 4 * h P = (h (2 • P) + h 0 - 2 * (h P + h P)) - h 0 by ring]
  exact (abs_sub _ _).trans (add_le_add h1 le_rfl)

private lemma tateHeight_step_diff (P : A) (n : ℕ) :
    |h ((2 ^ (n + 1)) • P) / 4 ^ (n + 1) - h ((2 ^ n) • P) / 4 ^ n| ≤
      (C + |h 0|) / 4 * (1 / 4 : ℝ) ^ n := by
  have h4pos : (0 : ℝ) < 4 ^ (n + 1) := by positivity
  rw [show h ((2 ^ (n + 1)) • P) / 4 ^ (n + 1) - h ((2 ^ n) • P) / 4 ^ n =
      (h (2 • ((2 ^ n) • P)) - 4 * h ((2 ^ n) • P)) / 4 ^ (n + 1) by
        rw [pow_succ', pow_succ', mul_smul]
        field_simp,
    abs_div, abs_of_pos h4pos]
  refine (div_le_div_of_nonneg_right (tateHeight_doubling_diff hC ((2 ^ n) • P))
    h4pos.le).trans_eq ?_
  rw [pow_succ', one_div, inv_pow]
  ring

/-- Under an approximate parallelogram law, the Tate rescaled sequence `n ↦ h(2^n • P) / 4^n`
is Cauchy and converges to `tateHeight h P`. -/
theorem tateHeight_tendsto (P : A) :
    Tendsto (fun n : ℕ => h ((2 ^ n) • P) / 4 ^ n) atTop (nhds (tateHeight h P)) :=
  CauchySeq.tendsto_limUnder <| cauchySeq_of_le_geometric (1 / 4) ((C + |h 0|) / 4) (by norm_num)
    fun n => by rw [Real.dist_eq, abs_sub_comm]; exact tateHeight_step_diff hC P n

private lemma tateHeight_finite_diff (P : A) (N : ℕ) :
    |h ((2 ^ N) • P) / 4 ^ N - h P| ≤ (C + |h 0|) / 3 * (1 - (1 / 4 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    refine (abs_sub_le _ (h ((2 ^ N) • P) / 4 ^ N) _).trans
      ((add_le_add (tateHeight_step_diff hC P N) ih).trans_eq ?_)
    rw [pow_succ']
    ring

/-- **Tate's Bounded-Difference Theorem:** `|tateHeight h P - h P| ≤ (C + |h 0|) / 3`. -/
theorem abs_tateHeight_sub_le (P : A) : |tateHeight h P - h P| ≤ (C + |h 0|) / 3 := by
  have hC0 : 0 ≤ C + |h 0| := (abs_nonneg _).trans (tateHeight_doubling_diff hC 0)
  exact le_of_tendsto ((tateHeight_tendsto hC P).sub tendsto_const_nhds).abs <|
    Eventually.of_forall fun N => (tateHeight_finite_diff hC P N).trans <|
      mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- Quadratic doubling for `tateHeight`: `tateHeight h (2 • P) = 4 * tateHeight h P`. -/
theorem tateHeight_two_nsmul (P : A) : tateHeight h (2 • P) = 4 * tateHeight h P := by
  have h4 := ((tendsto_add_atTop_iff_nat (f := fun n => h ((2 ^ n) • P) / 4 ^ n) 1).mpr
    (tateHeight_tendsto hC P)).const_mul 4
  have heq : (fun n : ℕ => 4 * (h ((2 ^ (n + 1)) • P) / 4 ^ (n + 1))) =
      fun n : ℕ => h ((2 ^ n) • (2 • P)) / 4 ^ n := funext fun n => by
    rw [pow_succ, mul_smul, pow_succ']
    field_simp
  exact tendsto_nhds_unique (tateHeight_tendsto hC (2 • P)) (heq ▸ h4)

/-- **Exact Parallelogram Law** for the Tate canonical height `tateHeight h`. -/
theorem tateHeight_parallelogram (P Q : A) :
    tateHeight h (P + Q) + tateHeight h (P - Q) = 2 * (tateHeight h P + tateHeight h Q) := by
  have hlim := (((tateHeight_tendsto hC (P + Q)).add (tateHeight_tendsto hC (P - Q))).sub
    (((tateHeight_tendsto hC P).add (tateHeight_tendsto hC Q)).const_mul 2)).abs
  have hrhs : Tendsto (fun n : ℕ => C * (1 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C
  have hle (n : ℕ) : |h ((2 ^ n) • (P + Q)) / 4 ^ n + h ((2 ^ n) • (P - Q)) / 4 ^ n -
      2 * (h ((2 ^ n) • P) / 4 ^ n + h ((2 ^ n) • Q) / 4 ^ n)| ≤ C * (1 / 4 : ℝ) ^ n := by
    have h1 := hC ((2 ^ n) • P) ((2 ^ n) • Q)
    have hpos : (0 : ℝ) < 4 ^ n := by positivity
    rw [← smul_add, ← smul_sub] at h1
    rw [show h ((2 ^ n) • (P + Q)) / 4 ^ n + h ((2 ^ n) • (P - Q)) / 4 ^ n -
        2 * (h ((2 ^ n) • P) / 4 ^ n + h ((2 ^ n) • Q) / 4 ^ n) =
        (h ((2 ^ n) • (P + Q)) + h ((2 ^ n) • (P - Q)) -
          2 * (h ((2 ^ n) • P) + h ((2 ^ n) • Q))) / 4 ^ n by ring,
      abs_div, abs_of_pos hpos, one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h1 hpos.le
  linarith [abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' hlim hrhs hle) (abs_nonneg _))]

theorem tateHeight_zero : tateHeight h 0 = 0 := by
  have h2 := tateHeight_two_nsmul hC 0
  rw [nsmul_zero] at h2
  linarith

theorem tateHeight_neg (P : A) : tateHeight h (-P) = tateHeight h P := by
  have hp := tateHeight_parallelogram hC 0 P
  rw [zero_add, zero_sub, tateHeight_zero hC, zero_add] at hp
  linarith

/-- **Quadratic Homogeneity (`ℕ`-scaling):** `tateHeight h (n • P) = n^2 * tateHeight h P`. -/
theorem tateHeight_nsmul (n : ℕ) (P : A) :
    tateHeight h (n • P) = (n : ℝ) ^ 2 * tateHeight h P := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tateHeight_zero hC]
  | one => simp
  | more n ih0 ih1 =>
    have hp := tateHeight_parallelogram hC ((n + 1) • P) P
    have hadd : (n + 1) • P + P = (n + 2) • P := (succ_nsmul P (n + 1)).symm
    have hsub : (n + 1) • P - P = n • P := by rw [succ_nsmul, add_sub_cancel_right]
    rw [hadd, hsub, ih0, ih1] at hp
    push_cast at hp ⊢
    linear_combination hp

/-- **Quadratic Homogeneity (`ℤ`-scaling):** `tateHeight h (m • P) = m^2 * tateHeight h P`. -/
theorem tateHeight_zsmul (m : ℤ) (P : A) :
    tateHeight h (m • P) = (m : ℝ) ^ 2 * tateHeight h P := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul, tateHeight_nsmul hC k P, Int.cast_natCast]
  · rw [neg_zsmul, natCast_zsmul, tateHeight_neg hC, tateHeight_nsmul hC k P,
      Int.cast_neg, Int.cast_natCast, neg_sq]

theorem tateHeight_nonneg (hnonneg : ∀ P : A, 0 ≤ h P) (P : A) : 0 ≤ tateHeight h P :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (tateHeight_tendsto hC P) fun _ =>
    div_nonneg (hnonneg _) (by positivity)

omit hC in
theorem tatePairing_symm (P Q : A) : tatePairing h P Q = tatePairing h Q P := by
  rw [tatePairing, tatePairing, add_comm P Q]
  ring

theorem tatePairing_self (P : A) : tatePairing h P P = tateHeight h P := by
  rw [tatePairing, ← two_nsmul P, tateHeight_two_nsmul hC P]
  ring

private lemma tateHeight_triple_sum (X Y Z : A) :
    tateHeight h (X + Y + Z) + tateHeight h X + tateHeight h Y + tateHeight h Z =
      tateHeight h (X + Y) + tateHeight h (Y + Z) + tateHeight h (Z + X) := by
  have halt (U V W : A) :
      4 * tateHeight h U + 4 * tateHeight h (V - W) =
        2 * (tateHeight h (U + V - W) + tateHeight h (W + U - V)) := by
    have hp := tateHeight_parallelogram hC (U + V - W) (U - V + W)
    rw [show (U + V - W) + (U - V + W) = 2 • U by abel,
      show (U + V - W) - (U - V + W) = 2 • (V - W) by abel,
      tateHeight_two_nsmul hC, tateHeight_two_nsmul hC, show U - V + W = W + U - V by abel] at hp
    exact hp
  have p1 := tateHeight_parallelogram hC (X + Y) Z
  have p2 := tateHeight_parallelogram hC X (Y + Z)
  have p3 := tateHeight_parallelogram hC (Z + X) Y
  have pyz := tateHeight_parallelogram hC Y Z
  have pzx := tateHeight_parallelogram hC Z X
  have pxy := tateHeight_parallelogram hC X Y
  rw [show X + (Y + Z) = X + Y + Z from (add_assoc _ _ _).symm,
    show X - (Y + Z) = -(Y + Z - X) by abel, tateHeight_neg hC] at p2
  rw [show Z + X + Y = X + Y + Z by abel] at p3
  linarith [halt X Y Z, halt Y Z X, halt Z X Y, show Z + X = X + Z from add_comm _ _]

/-- Left additivity of `tatePairing`: `⟨P + Q, R⟩ = ⟨P, R⟩ + ⟨Q, R⟩`. -/
theorem tatePairing_add_left (P Q R : A) :
    tatePairing h (P + Q) R = tatePairing h P R + tatePairing h Q R := by
  have htr := tateHeight_triple_sum hC P Q R
  rw [add_comm R P] at htr
  simp only [tatePairing]
  linarith

theorem tatePairing_zsmul_left (m : ℤ) (P Q : A) :
    tatePairing h (m • P) Q = (m : ℝ) * tatePairing h P Q := by
  let f : A →+ ℝ :=
    { toFun := fun X => tatePairing h X Q
      map_zero' := by simp [tatePairing, tateHeight_zero hC]
      map_add' := fun X Y => tatePairing_add_left hC X Y Q }
  simpa [f] using map_zsmul f m P

theorem tatePairing_zsmul_right (m : ℤ) (P Q : A) :
    tatePairing h P (m • Q) = (m : ℝ) * tatePairing h P Q := by
  rw [tatePairing_symm, tatePairing_zsmul_left hC, tatePairing_symm]

/-- **Cauchy–Schwarz Inequality** for the Néron–Tate pairing (when `h` is nonnegative). -/
theorem tatePairing_sq_le (hnonneg : ∀ X : A, 0 ≤ h X) (P Q : A) :
    tatePairing h P Q ^ 2 ≤ tateHeight h P * tateHeight h Q := by
  have hquad_int (a b : ℤ) : 0 ≤ (a : ℝ) ^ 2 * tateHeight h P +
      2 * (a : ℝ) * (b : ℝ) * tatePairing h P Q + (b : ℝ) ^ 2 * tateHeight h Q := by
    have hnn := tateHeight_nonneg hC hnonneg (a • P + b • Q)
    have hp : tatePairing h (a • P) (b • Q) = (a : ℝ) * (b : ℝ) * tatePairing h P Q := by
      rw [tatePairing_zsmul_left hC, tatePairing_zsmul_right hC]
      ring
    simp only [tatePairing, tateHeight_zsmul hC] at hp ⊢
    linarith
  have hquad (x : ℝ) :
      0 ≤ tateHeight h P * (x * x) + (2 * tatePairing h P Q) * x + tateHeight h Q :=
    Rat.denseRange_cast.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun r => by
      refine (div_nonneg (hquad_int r.num (r.den : ℤ))
        (by positivity : (0 : ℝ) ≤ (r.den : ℝ) ^ 2)).trans_eq ?_
      rw [Rat.cast_def r]
      field_simp [Nat.cast_ne_zero.mpr r.den_nz]
      push_cast
      ring
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  linarith

theorem tateHeight_eq_zero_of_isOfFinAddOrder {P : A} (hP : IsOfFinAddOrder P) :
    tateHeight h P = 0 := by
  obtain ⟨n, hn, hnP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
  have hmul : (n : ℝ) ^ 2 * tateHeight h P = 0 := by
    rw [← tateHeight_nsmul hC n P, hnP, tateHeight_zero hC]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))

theorem tateHeight_eq_zero_iff_mem_torsion [Northcott h] (hnonneg : ∀ X : A, 0 ≤ h X) (P : A) :
    tateHeight h P = 0 ↔ P ∈ AddCommGroup.torsion A := by
  rw [AddCommGroup.mem_torsion]
  refine ⟨fun hP => ?_, tateHeight_eq_zero_of_isOfFinAddOrder hC⟩
  have hfin : {X : A | h X ≤ (C + |h 0|) / 3}.Finite := Northcott.finite_le _
  let _inst : Finite {X : A | h X ≤ (C + |h 0|) / 3} := hfin.to_subtype
  obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ =>
    (⟨k • P, by
      have hk := abs_tateHeight_sub_le hC (k • P)
      rwa [tateHeight_nsmul hC k P, hP, mul_zero, zero_sub, abs_neg,
        abs_of_nonneg (hnonneg _)] at hk⟩ : {X : A | h X ≤ (C + |h 0|) / 3})
  have hdiff {m₁ m₂ : ℕ} (hlt : m₁ < m₂) (hm : m₁ • P = m₂ • P) : IsOfFinAddOrder P :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt,
      by rw [sub_nsmul P hlt.le, hm, add_neg_cancel]⟩
  exact (lt_or_gt_of_ne hne).elim (fun h => hdiff h (Subtype.ext_iff.mp heq))
    (fun h => hdiff h (Subtype.ext_iff.mp heq).symm)

theorem northcott_tateHeight [Northcott h] : Northcott (tateHeight h) where
  finite_le B := (Northcott.finite_le (B + (C + |h 0|) / 3)).subset fun P hP => by
    have hd := abs_tateHeight_sub_le hC P
    rw [abs_sub_comm] at hd
    have hdiff := (le_abs_self _).trans hd
    change h P ≤ B + (C + |h 0|) / 3
    change tateHeight h P ≤ B at hP
    linarith

end GeneralTate

section EllipticCurveNeronTate

variable {F : Type*} [Field F] [DecidableEq F] [AdmissibleAbsValues F]
  (W : WeierstrassCurve.Affine F)

/-- The Néron–Tate canonical height on an elliptic curve over a field with admissible absolute
values, obtained via Tate telescoping from `WeierstrassCurve.Affine.Point.naiveHeight`. -/
noncomputable def canonicalHeight (P : W.Point) : ℝ :=
  tateHeight (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) P

/-- The Néron–Tate bilinear pairing on an elliptic curve. -/
noncomputable def neronTatePairing (P Q : W.Point) : ℝ :=
  tatePairing (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) P Q

omit [DecidableEq F] in
private lemma naiveHeight_nonneg (P : W.Point) : 0 ≤ P.naiveHeight := by
  rw [WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight]
  exact Height.logHeight_nonneg _

/-- The Néron–Tate canonical height differs from the naive height by a bounded constant. -/
theorem canonicalHeight_sub_naiveHeight_le [W.IsElliptic] :
    ∃ B : ℝ, ∀ P : W.Point, |canonicalHeight W P - P.naiveHeight| ≤ B :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun C hC =>
    ⟨(C + |(0 : W.Point).naiveHeight|) / 3, fun P => abs_tateHeight_sub_le hC P⟩

theorem canonicalHeight_parallelogram [W.IsElliptic] (P Q : W.Point) :
    canonicalHeight W (P + Q) + canonicalHeight W (P - Q) =
      2 * (canonicalHeight W P + canonicalHeight W Q) :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_parallelogram hC P Q

theorem canonicalHeight_nsmul [W.IsElliptic] (n : ℕ) (P : W.Point) :
    canonicalHeight W (n • P) = (n : ℝ) ^ 2 * canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_nsmul hC n P

theorem canonicalHeight_zsmul [W.IsElliptic] (m : ℤ) (P : W.Point) :
    canonicalHeight W (m • P) = (m : ℝ) ^ 2 * canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_zsmul hC m P

theorem canonicalHeight_nonneg [W.IsElliptic] (P : W.Point) : 0 ≤ canonicalHeight W P :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_nonneg hC (naiveHeight_nonneg W) P

theorem neronTatePairing_add_left [W.IsElliptic] (P Q R : W.Point) :
    neronTatePairing W (P + Q) R = neronTatePairing W P R + neronTatePairing W Q R :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_add_left hC P Q R

theorem neronTatePairing_cauchy_schwarz [W.IsElliptic] (P Q : W.Point) :
    neronTatePairing W P Q ^ 2 ≤ canonicalHeight W P * canonicalHeight W Q :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tatePairing_sq_le hC (naiveHeight_nonneg W) P Q

theorem canonicalHeight_eq_zero_iff_mem_torsion [W.IsElliptic]
    [Northcott (Height.logHeight₁ (K := F))] (P : W.Point) :
    canonicalHeight W P = 0 ↔ P ∈ AddCommGroup.torsion W.Point :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    tateHeight_eq_zero_iff_mem_torsion hC (naiveHeight_nonneg W) P

instance instNorthcottCanonicalHeight [W.IsElliptic] [Northcott (Height.logHeight₁ (K := F))] :
    Northcott (canonicalHeight W) :=
  (WeierstrassCurve.Affine.approx_parallelogram_law W).elim fun _ hC =>
    northcott_tateHeight hC

end EllipticCurveNeronTate

end TateCanonicalHeight

end Cslib.AlgebraicGeometry.WeilHeightAndMahlerMeasure
