/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.CompositeNormalForm.GaussianCoupling
public import CslibFrontier.Crypto.Computational.LWE.CompositeNormalForm.NumberTheory
public import CslibFrontier.Crypto.Computational.LWE.CompositeNormalForm.Submatrix
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Mixture
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Composite-Modulus LWE Normal Form (BLPRS13 Lemma 2.12)

Formalizes the normal-form transformation for composite-modulus continuous-error LWE
([BrakerskiLangloisPeikertRegevStehle2013], STOC 2013 / arXiv:1306.0281, Lemma 2.12 and
Claim 2.13, pp. 7–9).

Given `m₀ + m'` LWE (or uniform) samples `(a_i, b_i)` over `(ZMod q)ⁿ × UnitAddCircle` with
`q ≥ 25`, `n ≥ 1`, and `m₀ ≥ 16 n + ⌈4 ln ln q⌉`:
1. Using the first `m₀` samples, `extractInvertibleSubmatrix` finds an `n × n` block `Abar`
   with `IsUnit Abar.det` over `ZMod q` with failure probability at most `2 * exp (-1) ≤ 3 / 4`
   (`prob_extractInvertibleSubmatrix_default_fail_le_three_fourths`).
2. Given `bbar` on the selected `n` rows and discrete Gaussian width `s ≥ η_ε(q⁻¹ ℤⁿ)`, sampling
   `w ← D_{q⁻¹ ℤⁿ, s, unitCircleRep(bbar)}` and transforming the `m'` fresh samples `(a, b)` to
   `(-(a ᵥ* Abar⁻¹), b + ⟨a', w mod q⟩ / q)`:
   - preserves the uniform distribution `Measure.pi (fun _ ↦ unifTorusMeasure n q)` exactly
     conditioned on non-abort (`bind_compositeNormalFormKernel_unif`);
   - maps `Measure.pi (fun _ ↦ torusLWEMeasure q secret α)` within total variation `16 * ε`
     (half-L¹ distance `8 * ε`) conditioned on non-abort to `lweSecretMixture` with secret
     `z ← D_{ℤⁿ, q √(α² + s²)} mod q` (`tvDist_bind_compositeNormalFormKernel_lwe_le`), and with
     `s = α` gives `D_{ℤⁿ, √2 q α} mod q` (`tvDist_bind_compositeNormalFormKernel_lwe_self_le`);
   - yields distinguishing advantage reduction `(advNormal - 8 * ε) / 4 ≤ advReduced`
     (`distinguishing_advantage_compositeNormalForm`).
-/

public section

namespace Cslib.Crypto.LWE.CompositeNormalForm

open MeasureTheory ProbabilityTheory Cslib.Crypto.LWE.ModulusSwitch Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.MeasureTheory ZLattice
open scoped Matrix NNReal ENNReal

section PrefixBounds

/-- Phase-1 sample count `16 * n` in [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13. -/
@[expose] def blprsPrefixM₁ (n : ℕ) : ℕ := 16 * n

/-- Phase-2 sample count `⌈4 ln ln q⌉` in [BrakerskiLangloisPeikertRegevStehle2013],
Claim 2.13. -/
noncomputable def blprsPrefixM₂ (q : ℕ) : ℕ := Nat.ceil (4 * Real.log (Real.log q))

/-- Total prefix length `m₀ = 16 * n + ⌈4 ln ln q⌉` for composite normal form. -/
noncomputable def blprsPrefixLen (n q : ℕ) : ℕ := blprsPrefixM₁ n + blprsPrefixM₂ q

/-- Default abort probability of `extractInvertibleSubmatrix` is at most `2 * exp (-1)`. -/
theorem prob_extractInvertibleSubmatrix_default_fail_le {q n m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤
      2 * Real.exp (-1) := by
  have hm₁ : (16 : ℝ) * n ≤ blprsPrefixM₁ n := by
    simp only [blprsPrefixM₁]; push_cast; linarith
  have hm₂ : (4 : ℝ) * Real.log (Real.log q) ≤ blprsPrefixM₂ q := by
    simpa [blprsPrefixM₂] using Nat.le_ceil (4 * Real.log (Real.log q))
  have hfail := prob_extractInvertibleSubmatrix_fail_le hq hn (t₁ := 16) (t₂ := 4)
    (by norm_num) (by norm_num) hm₁ hm₂ hm₀
  have hexp1 : Real.exp (-(16 : ℝ) * n / 16) ≤ Real.exp (-1) := by
    refine Real.exp_le_exp.mpr ?_
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hexp2 : Real.exp (-(4 : ℝ) / 4) = Real.exp (-1) := by ring_nf
  linarith

/-- Default abort probability of `extractInvertibleSubmatrix` is at most `3 / 4` (so success
probability is at least `1 / 4`). -/
theorem prob_extractInvertibleSubmatrix_default_fail_le_three_fourths {q n m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤ (3 / 4 : ℝ) := by
  have hexp_neg1 : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
    have hgt : (8 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
  linarith [prob_extractInvertibleSubmatrix_default_fail_le hq hn hm₀]

end PrefixBounds

section UnitCircleLiftAndAlgebra

/-- Measurable fundamental-domain representative in `[0, 1)` of an element of `UnitAddCircle`. -/
noncomputable def unitCircleRep (u : UnitAddCircle) : ℝ :=
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 u : Set.Ico (0 : ℝ) (0 + 1)).val

private lemma measurable_unitCircleRep : Measurable unitCircleRep := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact measurable_subtypeVal.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable

private lemma unitCircleRep_coe (u : UnitAddCircle) : (unitCircleRep u : UnitAddCircle) = u := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).symm_apply_apply u

private lemma exists_int_unitCircleRep_coe (x : ℝ) :
    ∃ k : ℤ, unitCircleRep (x : UnitAddCircle) = x + k := by
  have hcoe : ((unitCircleRep (x : UnitAddCircle) - x : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, unitCircleRep_coe, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hk
  linarith

/-- Single-sample linear normal-form map `(a, b) ↦ (-(a ᵥ* Abar⁻¹), b + ⟨a', z⟩ / q)`. -/
noncomputable def normalFormSample {n q : ℕ} (Abar : Matrix (Fin n) (Fin n) (ZMod q))
    (z : Fin n → ZMod q) (p : (Fin n → ZMod q) × UnitAddCircle) :
    (Fin n → ZMod q) × UnitAddCircle :=
  let a' : Fin n → ZMod q := -(p.1 ᵥ* Abar⁻¹)
  let b' : UnitAddCircle :=
    p.2 + (↑(((∑ i : Fin n, (a' i).val * (z i).val : ℕ) : ℝ) / (q : ℝ)) : UnitAddCircle)
  (a', b')

private lemma isProbabilityMeasure_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measurable_normalFormSample {n q : ℕ} [NeZero q]
    (Abar : Matrix (Fin n) (Fin n) (ZMod q)) (z : Fin n → ZMod q) :
    Measurable (normalFormSample Abar z) := by
  refine Measurable.prodMk
    ((measurable_of_countable (f := fun a : Fin n → ZMod q ↦ -(a ᵥ* Abar⁻¹))).comp
      measurable_fst) ?_
  have hf : Measurable (fun p : (Fin n → ZMod q) × UnitAddCircle ↦
      (↑(((∑ i : Fin n, (-(p.1 ᵥ* Abar⁻¹) i).val * (z i).val : ℕ) : ℝ) / (q : ℝ)) :
        UnitAddCircle)) :=
    (measurable_of_countable (f := fun a : Fin n → ZMod q ↦
      (↑(((∑ i : Fin n, (-(a ᵥ* Abar⁻¹) i).val * (z i).val : ℕ) : ℝ) / (q : ℝ)) :
        UnitAddCircle))).comp measurable_fst
  exact measurable_snd.add hf

private lemma coe_div_zmod_eq {q : ℕ} [NeZero q] (m : ℕ) :
    (↑((m : ℝ) / (q : ℝ)) : UnitAddCircle) = ↑(((m : ZMod q).val : ℝ) / (q : ℝ)) := by
  have hmod : m % q + q * (m / q) = m := by
    rw [add_comm]; exact Nat.div_add_mod m q
  have hval : (m : ZMod q).val = m % q := ZMod.val_natCast q m
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hsplit : (m : ℝ) / (q : ℝ) = ((m : ZMod q).val : ℝ) / (q : ℝ) + (((m / q : ℕ) : ℤ) : ℝ) := by
    rw [hval]
    have hm : (m : ℝ) = ((m % q : ℕ) : ℝ) + (q : ℝ) * ((m / q : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    rw [hm, add_div, mul_div_cancel_left₀ _ hq0, Int.cast_natCast]
  have hz : ((((m / q : ℕ) : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨((m / q : ℕ) : ℤ), by simp [zsmul_eq_mul]⟩
  rw [hsplit, AddCircle.coe_add, hz, add_zero]

private lemma coe_div_dotProduct_eq {n q : ℕ} [NeZero q] (u v : Fin n → ZMod q) :
    (↑(((∑ i : Fin n, (u i).val * (v i).val : ℕ) : ℝ) / (q : ℝ)) : UnitAddCircle) =
      ↑(((dotProduct u v).val : ℝ) / (q : ℝ)) := by
  rw [coe_div_zmod_eq (∑ i : Fin n, (u i).val * (v i).val)]
  have hsum : ((∑ i : Fin n, (u i).val * (v i).val : ℕ) : ZMod q) = dotProduct u v := by
    push_cast [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hsum]

private lemma gridMod_add_fracVecLin {n q : ℕ} [NeZero q] (w : ↥(gridLattice n q))
    (u' : Fin n → ℤ) :
    gridMod q (w.val + fracVecLin q u') = gridMod q w.val + fun j ↦ (u' j : ZMod q) := by
  obtain ⟨u, hu⟩ := (ModulusSwitch.mem_gridLattice_iff (q := q) w.val).mp w.property
  rw [hu, ← map_add, gridMod_fracVecLin, gridMod_fracVecLin]
  funext j
  simp

private lemma normalFormSample_lwe_cancel {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det)
    (a secret z' : Fin n → ZMod q) (e : UnitAddCircle) :
    normalFormSample Abar (z' + Abar *ᵥ secret)
        (a, ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) + e) =
      (-(a ᵥ* Abar⁻¹),
        ↑(((∑ i : Fin n, (-(a ᵥ* Abar⁻¹) i).val * (z' i).val : ℕ) : ℝ) / (q : ℝ)) + e) := by
  dsimp only [normalFormSample]
  refine Prod.ext rfl ?_
  set a' := -(a ᵥ* Abar⁻¹)
  have hcancel : dotProduct a secret + dotProduct a' (z' + Abar *ᵥ secret) =
      dotProduct a' z' := by
    have hmul : dotProduct a' (Abar *ᵥ secret) = -dotProduct a secret := by
      dsimp only [a']
      rw [neg_dotProduct, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hAbar, Matrix.vecMul_one]
    rw [dotProduct_add, hmul]
    ring
  dsimp only
  rw [add_assoc, add_comm e _, ← add_assoc, coe_div_dotProduct_eq a secret,
    coe_div_dotProduct_eq a' (z' + Abar *ᵥ secret),
    show (↑(((∑ i : Fin n, (-(a ᵥ* Abar⁻¹) i).val * (z' i).val : ℕ) : ℝ) / (q : ℝ)) :
        UnitAddCircle) = ↑(((a' ⬝ᵥ z').val : ℝ) / (q : ℝ)) from coe_div_dotProduct_eq a' z']
  congr 1
  rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  have hsum_eq :
      (((dotProduct a secret).val : ℝ) / (q : ℝ) +
          ((dotProduct a' (z' + Abar *ᵥ secret)).val : ℝ) / (q : ℝ)) -
        ((dotProduct a' z').val : ℝ) / (q : ℝ) =
      (((((dotProduct a secret).val + (dotProduct a' (z' + Abar *ᵥ secret)).val : ℕ) : ℤ) -
        ((dotProduct a' z').val : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
    push_cast; ring
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hmod_add : (dotProduct a secret).val + (dotProduct a' (z' + Abar *ᵥ secret)).val ≡
      (dotProduct a' z').val [MOD q] := by
    refine (ZMod.natCast_eq_natCast_iff _ _ q).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact hcancel
  have hdvd : (q : ℤ) ∣ (((dotProduct a secret).val +
      (dotProduct a' (z' + Abar *ᵥ secret)).val : ℕ) : ℤ) - ((dotProduct a' z').val : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_add.symm)
  obtain ⟨m, hm⟩ := hdvd
  rw [hsum_eq, hm]
  have hr : (((q : ℤ) * m : ℤ) : ℝ) / (q : ℝ) = (m : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hq0]
  rw [hr]
  exact ⟨m, by rw [zsmul_eq_mul, mul_one]⟩

private noncomputable def negVecMulEquiv {n q : ℕ} {Abar : Matrix (Fin n) (Fin n) (ZMod q)}
    (hAbar : IsUnit Abar.det) : (Fin n → ZMod q) ≃ (Fin n → ZMod q) where
  toFun a := -(a ᵥ* Abar⁻¹)
  invFun a' := -(a' ᵥ* Abar)
  left_inv a := by
    dsimp only
    rw [Matrix.neg_vecMul, neg_neg, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hAbar,
      Matrix.vecMul_one]
  right_inv a' := by
    dsimp only
    rw [Matrix.neg_vecMul, neg_neg, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hAbar,
      Matrix.vecMul_one]

private lemma map_normalFormSample_unif {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det) (z : Fin n → ZMod q) :
    (unifTorusMeasure n q).map (normalFormSample Abar z) = unifTorusMeasure n q := by
  let e := negVecMulEquiv hAbar
  have hmeas_n := measurable_normalFormSample Abar z
  ext S hS
  rw [Measure.map_apply hmeas_n hS]
  dsimp only [unifTorusMeasure]
  rw [Measure.prod_apply (hmeas_n hS), Measure.prod_apply hS]
  have hunif : ∀ a : Fin n → ZMod q,
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure {a} =
        ((Fintype.card (Fin n → ZMod q) : ℝ≥0∞))⁻¹ := fun a ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
      Cslib.Probability.PMF.uniformOfFintype_apply]
  have h_eq_sum (f : (Fin n → ZMod q) → ℝ≥0∞) :
      ∫⁻ a, f a ∂(Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure =
        ∑ a : Fin n → ZMod q, f a * ((Fintype.card (Fin n → ZMod q) : ℝ≥0∞))⁻¹ := by
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hunif a]
  rw [h_eq_sum, h_eq_sum]
  have hpre : ∀ a : Fin n → ZMod q,
      (volume : Measure UnitAddCircle)
          (Prod.mk a ⁻¹' (normalFormSample Abar z ⁻¹' S)) =
        (volume : Measure UnitAddCircle) (Prod.mk (e a) ⁻¹' S) := by
    intro a
    set c : UnitAddCircle :=
      ↑(((∑ i : Fin n, (e a i).val * (z i).val : ℕ) : ℝ) / (q : ℝ))
    have hset : Prod.mk a ⁻¹' (normalFormSample Abar z ⁻¹' S) =
        (fun b : UnitAddCircle ↦ b + c) ⁻¹' (Prod.mk (e a) ⁻¹' S) := by
      ext b; simp [normalFormSample, e, negVecMulEquiv, c]
    rw [hset]
    exact (measurePreserving_add_right (volume : Measure UnitAddCircle) c).measure_preimage
      (hS.preimage measurable_prodMk_left).nullMeasurableSet
  simp_rw [hpre]
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

private lemma map_normalFormSample_torusLWEMeasure {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det)
    (secret z' : Fin n → ZMod q) (α : ℝ) :
    (torusLWEMeasure q secret α).map (normalFormSample Abar (z' + Abar *ᵥ secret)) =
      torusLWEMeasure q z' α := by
  let e := negVecMulEquiv hAbar
  let φ : (Fin n → ZMod q) → (Fin n → ZMod q) × UnitAddCircle →
      (Fin n → ZMod q) × UnitAddCircle :=
    fun s p ↦ (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (s i).val : ℕ) : ℝ) / (q : ℝ)) + p.2)
  have hmeas_φ (s : Fin n → ZMod q) : Measurable (φ s) :=
    Measurable.prodMk measurable_fst
      (((measurable_of_countable (f := fun a : Fin n → ZMod q ↦
        (↑(((∑ i : Fin n, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ)) :
          UnitAddCircle))).comp measurable_fst).add measurable_snd)
  have hmeas_n := measurable_normalFormSample Abar (z' + Abar *ᵥ secret)
  have hcomp : normalFormSample Abar (z' + Abar *ᵥ secret) ∘ φ secret =
      φ z' ∘ Prod.map e id := by
    funext ⟨a, u⟩
    exact normalFormSample_lwe_cancel hAbar a secret z' u
  have hunif_map : Measure.map e
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]
    congr 1
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  dsimp only [torusLWEMeasure]
  rw [Measure.map_map hmeas_n (hmeas_φ secret), hcomp,
    ← Measure.map_map (hmeas_φ z') ((measurable_of_countable _).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id,
    Measure.map_id, hunif_map]

end UnitCircleLiftAndAlgebra

section ProductAndTotalVariationTools

private lemma tvDist_bind_left_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ : α → Measure β) (hκ : Measurable κ) [∀ x, IsProbabilityMeasure (κ x)] :
    tvDist (μ₁.bind κ) (μ₂.bind κ) ≤ tvDist μ₁ μ₂ := by
  have _ : IsProbabilityMeasure (μ₁.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]; simp⟩
  have _ : IsProbabilityMeasure (μ₂.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]; simp⟩
  obtain ⟨t, ht⟩ := exists_isHahnDecomposition (μ₁.bind κ) (μ₂.bind κ)
  have hmt : MeasurableSet t := ht.measurableSet
  have hreal (μ : Measure α) [IsProbabilityMeasure μ] (s : Set β) (hs : MeasurableSet s) :
      (μ.bind κ).real s = ∫ x, (κ x).real s ∂μ := by
    dsimp only [Measure.real]
    rw [Measure.bind_apply hs hκ.aemeasurable]
    symm
    exact integral_toReal
      ((Measure.measurable_coe hs).comp hκ).aemeasurable
      (ae_of_all μ fun x ↦ measure_lt_top (κ x) s)
  have hsub (s : Set β) (hs : MeasurableSet s) :
      |(μ₁.bind κ).real s - (μ₂.bind κ).real s| ≤ tvDist μ₁ μ₂ / 2 := by
    rw [hreal μ₁ s hs, hreal μ₂ s hs]
    have hf : Measurable (fun x ↦ (κ x).real s) :=
      ((Measure.measurable_coe hs).comp hκ).ennreal_toReal
    have hf_01 : ∀ x, (κ x).real s ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    simpa only [one_mul, sub_zero] using abs_integral_sub_le_tvDist_div_two μ₁ μ₂ hf hf_01
  rw [ht.tvDist_eq]
  have h1 : (μ₂.bind κ).real t - (μ₁.bind κ).real t ≤ tvDist μ₁ μ₂ / 2 :=
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact hsub t hmt)
  have h2 : (μ₁.bind κ).real tᶜ - (μ₂.bind κ).real tᶜ ≤ tvDist μ₁ μ₂ / 2 :=
    (le_abs_self _).trans (hsub tᶜ hmt.compl)
  linarith

private lemma measurable_uncurry_of_countable {γ β δ : Type*}
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    [MeasurableSpace β] [MeasurableSpace δ]
    (f : γ → β → δ) (hf : ∀ c, Measurable (f c)) :
    Measurable (Function.uncurry f) := by
  intro S hS
  have hpre : Function.uncurry f ⁻¹' S = ⋃ c : γ, ({c} : Set γ) ×ˢ (f c ⁻¹' S) := by
    ext ⟨c, b⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod ((hf c) hS)

private lemma measure_map_countable_apply {γ δ : Type*}
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ] [MeasurableSpace δ]
    (ν : Measure γ) {g : γ → δ} (hg : Measurable g) {S : Set δ} (hS : MeasurableSet S) :
    (ν.map g) S = ∑' c : γ, ν {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g c) := by
  classical
  rw [Measure.map_apply hg hS, ← lintegral_indicator_one (hg hS),
    lintegral_countable' (f := (g ⁻¹' S).indicator 1)]
  refine tsum_congr fun c ↦ ?_
  simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, mul_comm]

private lemma bind_prod_map_kernel {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [Countable γ] [MeasurableSingletonClass γ]
    (ν : Measure α) (μ : Measure β) [IsProbabilityMeasure μ]
    (κ : α → Measure γ) (hκ : Measurable κ)
    (f : γ → β → δ) (hf : ∀ c, Measurable (f c)) :
    (ν.prod μ).bind (fun p ↦ (κ p.1).map fun c ↦ f c p.2) =
      (ν.bind κ).bind fun c ↦ μ.map fun b ↦ f c b := by
  classical
  have hLHS : ∀ S : Set δ, MeasurableSet S → ∀ p : α × β,
      ((κ p.1).map fun c ↦ f c p.2) S =
        ∑' c : γ, (κ p.1) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c p.2) := fun S hS p ↦
    measure_map_countable_apply (κ p.1)
      ((measurable_uncurry_of_countable f hf).comp (measurable_id.prodMk measurable_const)) hS
  have hm_term : ∀ S : Set δ, MeasurableSet S → ∀ c : γ,
      Measurable (fun p : α × β ↦
        (κ p.1) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c p.2)) := fun S hS c ↦ by
    have hfun : (fun p : α × β ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c p.2)) =
        ((f c ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞))) ∘ Prod.snd := rfl
    have hm1 : Measurable (fun p : α × β ↦ (κ p.1) {c}) :=
      ((Measure.measurable_coe (measurableSet_singleton c)).comp hκ).comp measurable_fst
    exact hm1.mul (hfun ▸ (measurable_one.indicator ((hf c) hS)).comp measurable_snd)
  have hmap_meas : Measurable (fun p : α × β ↦ (κ p.1).map fun c ↦ f c p.2) :=
    Measure.measurable_of_measurable_coe _ fun S hS ↦ by
      simp_rw [hLHS S hS]; exact Measurable.tsum (hm_term S hS)
  have hrhs_meas : Measurable (fun c : γ ↦ μ.map fun b ↦ f c b) := measurable_of_countable _
  ext S hS
  rw [Measure.bind_apply hS hmap_meas.aemeasurable, Measure.bind_apply hS hrhs_meas.aemeasurable]
  simp_rw [hLHS S hS]
  rw [lintegral_prod _ (Measurable.tsum (hm_term S hS)).aemeasurable]
  have hinner : ∀ a : α,
      ∫⁻ b, ∑' c : γ, (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b) ∂μ =
        ∑' c : γ, (κ a) {c} * (μ.map fun b ↦ f c b) S := fun a ↦ by
    have htsum_μ := lintegral_tsum (μ := μ)
      (f := fun c b ↦ (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b))
      (fun c ↦ (measurable_const.mul (measurable_const.indicator ((hf c) hS))).aemeasurable)
    rw [htsum_μ]
    refine tsum_congr fun c ↦ ?_
    rw [show (fun b ↦ (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b)) =
          fun b ↦ (κ a) {c} * (f c ⁻¹' S).indicator 1 b from rfl,
      lintegral_const_mul _ (measurable_one.indicator ((hf c) hS)),
      lintegral_indicator_one ((hf c) hS), Measure.map_apply (hf c) hS]
  simp_rw [hinner]
  have htsum_ν := lintegral_tsum (μ := ν)
    (f := fun c x ↦ (κ x) {c} * (μ.map fun b ↦ f c b) S)
    (fun c ↦
      (((Measure.measurable_coe (measurableSet_singleton c)).comp hκ).mul_const _).aemeasurable)
  rw [htsum_ν, lintegral_countable' (f := fun a ↦ (μ.map fun b ↦ f a b) S)]
  refine tsum_congr fun c ↦ ?_
  have hm_c : Measurable (fun a : α ↦ (κ a) {c}) :=
    (Measure.measurable_coe (measurableSet_singleton c)).comp hκ
  rw [lintegral_mul_const _ hm_c,
    ← Measure.bind_apply (measurableSet_singleton c) hκ.aemeasurable, mul_comm]

private lemma map_split_pi {m₀ m' : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    Measure.pi (fun _ : Fin (m₀ + m') ↦ μ₀) =
      ((Measure.pi fun _ : Fin m₀ ↦ μ₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀)).map
        (fun p ↦ Fin.append p.1 p.2) := by
  have hmeas : Measurable (fun p : (Fin m₀ → X) × (Fin m' → X) ↦ Fin.append p.1 p.2) := by
    rw [measurable_pi_iff]
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
    · simpa [Fin.append_right, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin m₀ → X) × (Fin m' → X) ↦ Fin.append p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin m₀ ↦ s (Fin.castAdd m' i)) ×ˢ
        (Set.univ.pi fun j : Fin m' ↦ s (Fin.natAdd m₀ j)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd m' i),
        fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd m₀ j)⟩
    · rintro ⟨hu, hv⟩ k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa [Fin.append_left] using hu i
      · simpa [Fin.append_right] using hv j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private lemma prod_prod_swap_mid {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (ν₁ : Measure γ) (ν₂ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun q : (α × β) × (γ × δ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let a₁ := MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ × δ)
  let a₂ := MeasurableEquiv.prodAssoc (α := β) (β := γ) (γ := δ)
  let a₃ := MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β × δ)
  have h1 : Measure.map a₁ ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) = μ₁.prod (μ₂.prod (ν₁.prod ν₂)) :=
    Measure.prodAssoc_prod
  have hmid :
      (μ₂.prod (ν₁.prod ν₂)).map (fun q : β × γ × δ ↦ (q.2.1, (q.1, q.2.2))) =
        ν₁.prod (μ₂.prod ν₂) := by
    let a₂' := MeasurableEquiv.prodAssoc (α := γ) (β := β) (γ := δ)
    have hcomp : (fun q : β × γ × δ ↦ (q.2.1, (q.1, q.2.2))) =
        a₂' ∘ (Prod.map Prod.swap id) ∘ a₂.symm := by
      funext ⟨b, c, d⟩; rfl
    rw [hcomp, ← Measure.map_map a₂'.measurable
        ((measurable_swap.prodMap measurable_id).comp a₂.symm.measurable),
      ← Measure.map_map (measurable_swap.prodMap measurable_id) a₂.symm.measurable]
    have ha₂ : Measure.map a₂.symm (μ₂.prod (ν₁.prod ν₂)) = (μ₂.prod ν₁).prod ν₂ := by
      rw [← Measure.prodAssoc_prod (μ := μ₂) (ν := ν₁) (τ := ν₂), Measure.map_map a₂.symm.measurable
        a₂.measurable]
      simp [a₂]
    rw [ha₂, ← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.map_id,
      Measure.prod_swap, Measure.prodAssoc_prod]
  have h2 :
      Measure.map (Prod.map id (fun q : β × γ × δ ↦ (q.2.1, (q.1, q.2.2))))
        (μ₁.prod (μ₂.prod (ν₁.prod ν₂))) =
      μ₁.prod (ν₁.prod (μ₂.prod ν₂)) := by
    have hm : Measurable (fun q : β × γ × δ ↦ (q.2.1, (q.1, q.2.2))) :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, hmid]
  have h3 : Measure.map a₃.symm (μ₁.prod (ν₁.prod (μ₂.prod ν₂))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
    rw [← Measure.prodAssoc_prod (μ := μ₁) (ν := ν₁) (τ := μ₂.prod ν₂),
      Measure.map_map a₃.symm.measurable a₃.measurable]
    simp [a₃]
  have hcomp_tot :
      (fun q : (α × β) × (γ × δ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
        a₃.symm ∘ (Prod.map id (fun q : β × γ × δ ↦ (q.2.1, (q.1, q.2.2)))) ∘ a₁ := rfl
  have hm_mid : Measurable (fun q : β × γ × δ ↦ (q.2.1, (q.1, q.2.2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [hcomp_tot, ← Measure.map_map a₃.symm.measurable
      ((measurable_id.prodMap hm_mid).comp a₁.measurable),
    ← Measure.map_map (measurable_id.prodMap hm_mid) a₁.measurable, h1, h2, h3]

private lemma map_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ∀ m : ℕ, Measure.pi (fun _ : Fin m ↦ μ₁.prod μ₂) =
      ((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin m ↦ μ₂)).map
        (fun p i ↦ (p.1 i, p.2 i))
  | 0 => by
      ext S _
      have huniq1 : ∀ f : Fin 0 → α × β, f = fun i ↦ i.elim0 := fun f ↦ funext fun i ↦ i.elim0
      have hmeas : Measurable (fun (p : (Fin 0 → α) × (Fin 0 → β)) (i : Fin 0) ↦ (p.1 i, p.2 i)) :=
        measurable_pi_iff.mpr fun i ↦ i.elim0
      by_cases h0 : (fun i : Fin 0 ↦ i.elim0) ∈ S
      · have hS1 : S = Set.univ := by ext f; simp [huniq1 f, h0]
        rw [hS1, measure_univ, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
          measure_univ]
      · have hS0 : S = ∅ := by ext f; simp [huniq1 f, h0]
        rw [hS0, measure_empty, Measure.map_apply hmeas MeasurableSet.empty, Set.preimage_empty,
          measure_empty]
  | m + 1 => by
      have ih := map_pi_prod μ₁ μ₂ m
      let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) 0).symm
      let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).symm
      let e₃ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ β) 0).symm
      have he₁ : Measure.pi (fun _ : Fin (m + 1) ↦ μ₁.prod μ₂) =
          Measure.map e₁ ((μ₁.prod μ₂).prod (Measure.pi fun _ : Fin m ↦ μ₁.prod μ₂)) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁.prod μ₂) 0).symm.map_eq.symm
      have he₂ : Measure.pi (fun _ : Fin (m + 1) ↦ μ₁) =
          Measure.map e₂ (μ₁.prod (Measure.pi fun _ : Fin m ↦ μ₁)) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0).symm.map_eq.symm
      have he₃ : Measure.pi (fun _ : Fin (m + 1) ↦ μ₂) =
          Measure.map e₃ (μ₂.prod (Measure.pi fun _ : Fin m ↦ μ₂)) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₂) 0).symm.map_eq.symm
      have hmeas_ih :
          Measurable (fun p : (Fin m → α) × (Fin m → β) ↦ fun i : Fin m ↦ (p.1 i, p.2 i)) :=
        measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
      have hmeas_pack :
          Measurable (fun p : (Fin (m + 1) → α) × (Fin (m + 1) → β) ↦
            fun i : Fin (m + 1) ↦ (p.1 i, p.2 i)) :=
        measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd)
      let swap4 : (α × β) × ((Fin m → α) × (Fin m → β)) →
          (α × (Fin m → α)) × (β × (Fin m → β)) :=
        fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))
      have hcomm :
          (e₁ ∘ Prod.map id (fun p : (Fin m → α) × (Fin m → β) ↦ fun i : Fin m ↦ (p.1 i, p.2 i))) =
            (fun p : (Fin (m + 1) → α) × (Fin (m + 1) → β) ↦
              fun i : Fin (m + 1) ↦ (p.1 i, p.2 i)) ∘ (Prod.map e₂ e₃) ∘ swap4 := by
        funext q i
        refine Fin.cases rfl (fun j ↦ rfl) i
      have hprod :
          (μ₁.prod μ₂).prod
            (((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin m ↦ μ₂)).map
              (fun p i ↦ (p.1 i, p.2 i))) =
          ((μ₁.prod μ₂).prod
              ((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin m ↦ μ₂))).map
            (Prod.map id (fun p i ↦ (p.1 i, p.2 i))) := by
        rw [← Measure.map_prod_map _ _ measurable_id hmeas_ih, Measure.map_id]
      rw [he₁, ih, hprod, Measure.map_map e₁.measurable (measurable_id.prodMap hmeas_ih), hcomm]
      have hm_swap : Measurable swap4 :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      have hm23 : Measurable (Prod.map e₂ e₃) := e₂.measurable.prodMap e₃.measurable
      rw [← Measure.map_map hmeas_pack (hm23.comp hm_swap), ← Measure.map_map hm23 hm_swap,
        prod_prod_swap_mid, ← Measure.map_prod_map _ _ e₂.measurable e₃.measurable, ← he₂, ← he₃]

private lemma map_proj_injective_pi {m₀ n : ℕ} {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν]
    {idx : Fin n → Fin m₀} (hidx : Function.Injective idx) :
    (Measure.pi fun _ : Fin m₀ ↦ ν).map (fun f : Fin m₀ → β ↦ fun i : Fin n ↦ f (idx i)) =
      Measure.pi fun _ : Fin n ↦ ν := by
  classical
  have hmeas : Measurable (fun f : Fin m₀ → β ↦ fun i : Fin n ↦ f (idx i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin m₀ → Set β := fun k ↦ if hk : ∃ i, idx i = k then s hk.choose else Set.univ
  have hpre : (fun f : Fin m₀ → β ↦ fun i : Fin n ↦ f (idx i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hf k
      dsimp only [t]
      split_ifs with hk
      · exact (congrArg (fun x ↦ f x ∈ s hk.choose) hk.choose_spec).mp (hf hk.choose)
      · exact Set.mem_univ _
    · intro hf i
      have hk : ∃ j, idx j = idx i := ⟨i, rfl⟩
      have hch : hk.choose = i := hidx hk.choose_spec
      have hmem := hf (idx i)
      dsimp only [t] at hmem
      simp only [hk, ↓reduceDIte, hch] at hmem
      exact hmem
  have ht_meas : ∀ k, MeasurableSet (t k) := fun k ↦ by
    dsimp only [t]; split_ifs with hk
    · exact hs hk.choose
    · exact MeasurableSet.univ
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ k : Fin m₀, ν (t k) = ∏ i : Fin n, ν (t (idx i)) := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image idx)) (fun k _ hk ↦ ?_)]
    · rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hidx h)]
    · have hnot : ¬ ∃ i, idx i = k := fun ⟨i, hi⟩ ↦
        hk (Finset.mem_image_of_mem idx (Finset.mem_univ i) |> fun h ↦ by simpa [hi] using h)
      dsimp only [t]; simp only [hnot, ↓reduceDIte, measure_univ]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hk : ∃ j, idx j = idx i := ⟨i, rfl⟩
  dsimp only [t]
  simp only [hk, ↓reduceDIte, hidx hk.choose_spec]

private lemma pi_uniformOfFintype_eq {m₀ n q : ℕ} [NeZero q] :
    (Measure.pi fun _ : Fin m₀ ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure := by
  ext s hs
  rw [← Measure.sum_smul_dirac (Measure.pi fun _ : Fin m₀ ↦
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure)]
  have h1 : ∀ A₀ : Fin m₀ → Fin n → ZMod q,
      (Measure.pi fun _ : Fin m₀ ↦
          (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure) {A₀} =
        (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure {A₀} := by
    intro A₀
    rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton A₀),
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    simp only [PMF.toMeasure_apply_fintype, Set.indicator_singleton,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte]
    rw [← ENNReal.inv_pow]
  rw [← Measure.sum_smul_dirac
    (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure]
  simp only [h1]

private lemma bind_uniform_prod_eq_sum {α β Y : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace Y]
    (R : Measure β) [IsProbabilityMeasure R]
    (K : α × β → Measure Y) (hK : Measurable K) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure.prod R).bind K =
      ∑ a : α, ((Fintype.card α : ℝ≥0)⁻¹) • (R.bind fun b ↦ K (a, b)) := by
  have hcard_ne : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext S hS
  have hlp : ∫⁻ p : α × β, K p S ∂((Cslib.Probability.PMF.uniformOfFintype α).toMeasure.prod R) =
      ∫⁻ a : α, ∫⁻ b : β, K (a, b) S ∂R
        ∂(Cslib.Probability.PMF.uniformOfFintype α).toMeasure :=
    lintegral_prod (fun p ↦ K p S) ((Measure.measurable_coe hS).comp hK).aemeasurable
  rw [Measure.bind_apply hS hK.aemeasurable, hlp, lintegral_fintype]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hKa : Measurable (fun b : β ↦ K (a, b)) := hK.comp (measurable_const.prodMk measurable_id)
  have hne : (Fintype.card α : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    Cslib.Probability.PMF.uniformOfFintype_apply, smul_apply,
    Measure.bind_apply hS hKa.aemeasurable, mul_comm,
    ← ENNReal.coe_natCast (Fintype.card α), ← ENNReal.coe_inv hne]
  rfl

end ProductAndTotalVariationTools

section GaussianEquivalenceAndScaling

private lemma continuousGaussianMeasure_eq_map_toLp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    continuousGaussianMeasure (E := EuclideanSpace ℝ (Fin n)) α =
      Measure.map (WithLp.toLp 2)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)) := by
  have hc : (α / √(2 * Real.pi)) ^ 2 = α ^ 2 / (2 * Real.pi) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have hmeas_toLp : Measurable (WithLp.toLp (2 : ℝ≥0∞) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  have hmeas_scale :
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (α / √(2 * Real.pi)) • x) :=
    (continuous_const_smul (α / √(2 * Real.pi))).measurable
  dsimp only [continuousGaussianMeasure]
  rw [gaussianWeight_withDensity_eq_map_stdGaussian α hα,
    ← (measurePreserving_toLp_pi_gaussianReal (Fin n)).map_eq,
    Measure.map_map hmeas_scale hmeas_toLp]
  have hcomm :
      (fun x : Fin n → ℝ ↦ (α / √(2 * Real.pi)) • WithLp.toLp 2 x) =
        WithLp.toLp 2 ∘ (fun (x : Fin n → ℝ) (i : Fin n) ↦ (α / √(2 * Real.pi)) * x i) := by
    funext x; ext i; simp
  have hmeas_mul : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ (α / √(2 * Real.pi)) * x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  change Measure.map (fun x : Fin n → ℝ ↦ (α / √(2 * Real.pi)) • WithLp.toLp 2 x) _ = _
  rw [hcomm, ← Measure.map_map hmeas_toLp hmeas_mul,
    Measure.pi_map_pi (f := fun (_ : Fin n) (x : ℝ) ↦ (α / √(2 * Real.pi)) * x)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
  congr 2; funext _
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 2
  rw [mul_one]
  ext
  simp only [NNReal.coe_mk, hc]
  exact (Real.coe_toNNReal _ (by positivity)).symm

open scoped Pointwise in
private noncomputable def gridLatticeToIntEquiv (n q : ℕ) [NeZero q] :
    ↥(gridLattice n q) ≃ ↥(intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) where
  toFun w := ⟨(q : ℝ) • w.val, by
    have hsm : w.val ∈ (q : ℝ)⁻¹ • intLattice (1 : Matrix (Fin n) (Fin n) ℤ) := by
      rw [← gridLattice_eq_smul_intLattice q]; exact w.property
    obtain ⟨y, hy, hyw⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists w.val (q : ℝ)⁻¹
        (intLattice (1 : Matrix (Fin n) (Fin n) ℤ))).mp hsm
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have heq : (q : ℝ) • w.val = y := by
      rw [← hyw, smul_smul, mul_inv_cancel₀ hq0, one_smul]
    rwa [heq]⟩
  invFun y := ⟨(q : ℝ)⁻¹ • y.val, by
    rw [gridLattice_eq_smul_intLattice q]
    exact Submodule.smul_mem_pointwise_smul y.val (q : ℝ)⁻¹
      (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) y.property⟩
  left_inv w := by
    ext1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    simp [smul_smul, hq0]
  right_inv y := by
    ext1
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    simp [smul_smul, hq0]

/-- Discrete Gaussian over `ℤⁿ` reduced modulo `q`: `D_{ℤⁿ, σ} mod q`. -/
noncomputable def normalFormSecretPMF (n q : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    PMF (Fin n → ZMod q) :=
  (ZLattice.discreteGaussian (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) σ hσ 0).map
    fun y j ↦ (gridCoord 1 y.val j : ZMod q)

private lemma map_gridMod_discreteGaussian_gridLattice {n q : ℕ} [NeZero q]
    (β : ℝ) (hβ : 0 < β) :
    (ZLattice.discreteGaussian (gridLattice n q) β hβ 0).map (fun w ↦ gridMod q w.val) =
      normalFormSecretPMF n q ((q : ℝ) * β)
        (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) hβ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hqβ : 0 < (q : ℝ) * β := mul_pos hq_pos hβ
  let e := gridLatticeToIntEquiv n q
  have hwt : ∀ w : ↥(gridLattice n q),
      gaussianWeight β (w.val - 0) = gaussianWeight ((q : ℝ) * β) ((e w).val - 0) := fun w ↦ by
    have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hnorm : ‖(e w).val‖ = (q : ℝ) * ‖w.val‖ := by
      change ‖(q : ℝ) • w.val‖ = (q : ℝ) * ‖w.val‖
      rw [norm_smul, Real.norm_of_nonneg hq_pos.le]
    simp only [sub_zero, gaussianWeight, hnorm]
    congr 1
    field_simp [hq0]
  have hgauss :
      (ZLattice.discreteGaussian (gridLattice n q) β hβ 0).map e =
        ZLattice.discreteGaussian (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((q : ℝ) * β)
          hqβ 0 := by
    ext y
    rw [PMF.map_apply]
    refine (tsum_eq_single (e.symm y) fun w hw ↦ ?_).trans ?_
    · simp [show y ≠ e w from fun h ↦ hw (e.symm_apply_eq.mpr h).symm]
    · simp only [e.apply_symm_apply, ↓reduceIte]
      simp_rw [ZLattice.discreteGaussian_apply]
      rw [hwt, e.apply_symm_apply]
      congr 2
      dsimp only [ZLattice.gaussianMass]
      simp_rw [hwt]
      exact e.tsum_eq (fun y' ↦ gaussianWeight ((q : ℝ) * β) (y'.val - 0))
  have hmod : (fun w : ↥(gridLattice n q) ↦ gridMod q w.val) =
      (fun y : ↥(intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ↦
        fun j ↦ (gridCoord 1 y.val j : ZMod q)) ∘ e := by
    funext w j
    change (gridCoord q w.val j : ZMod q) = (gridCoord 1 ((q : ℝ) • w.val) j : ZMod q)
    simp [gridCoord, PiLp.smul_apply, smul_eq_mul]
  rw [hmod, ← PMF.map_comp, hgauss]
  rfl

private lemma normalFormSecretPMF_self_eq {n q : ℕ} [NeZero q] {α : ℝ} (hα : 0 < α) :
    normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + α ^ 2))
        (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Real.sqrt_pos.mpr (by positivity))) =
      normalFormSecretPMF n q (√2 * (q : ℝ) * α)
        (mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
          (Nat.cast_pos.mpr (NeZero.pos q))) hα) := by
  have hσ : (q : ℝ) * √(α ^ 2 + α ^ 2) = √2 * (q : ℝ) * α := by
    rw [← two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq hα.le]
    ring
  congr 1

end GaussianEquivalenceAndScaling

section CompositeNormalFormKernelAndTheorem

/-- Ideal `m'`-sample LWE distribution with secret sampled from `secretPMF`. -/
noncomputable def lweSecretMixture (m' q : ℕ) [NeZero q] {n : ℕ}
    (secretPMF : PMF (Fin n → ZMod q)) (α : ℝ) :
    Measure (Fin m' → (Fin n → ZMod q) × UnitAddCircle) :=
  secretPMF.toMeasure.bind fun z ↦ Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q z α

/-- Abort probability of `extractInvertibleSubmatrix` on uniform `(ZMod q)^(m₀ × n)`. -/
noncomputable def abortProb (m₀ n q : ℕ) [NeZero q] : ℝ≥0∞ :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
    {A | extractInvertibleSubmatrix m₀ n q A = none}

/-- The BLPRS13 composite-modulus LWE normal-form transformation kernel
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8). Aborts with `Sum.inl ()` if
`extractInvertibleSubmatrix` fails, and otherwise samples `w ← D_{q⁻¹ ℤⁿ, s, rep(bbar)}`
to transform the `m'` remaining samples into `Sum.inr`. -/
noncomputable def compositeNormalFormKernel {m₀ m' n q : ℕ} (s : ℝ) (hs : 0 < s)
    (samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) :
    Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
  let A₀ : Fin m₀ → Fin n → ZMod q := fun i ↦ (samples (Fin.castAdd m' i)).1
  let b₀ : Fin m₀ → UnitAddCircle := fun i ↦ (samples (Fin.castAdd m' i)).2
  match extractInvertibleSubmatrix m₀ n q A₀ with
  | none => Measure.dirac (Sum.inl ())
  | some idx =>
    let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
    let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ unitCircleRep (b₀ (idx i)))
    (ZLattice.discreteGaussian (gridLattice n q) s hs c).toMeasure.map
      fun (w : ↥(gridLattice n q)) ↦
        Sum.inr fun j : Fin m' ↦
          normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))

private lemma isProbabilityMeasure_compositeNormalFormKernel {m₀ m' n q : ℕ}
    (s : ℝ) (hs : 0 < s) (samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs samples) := by
  dsimp only [compositeNormalFormKernel]
  cases h : extractInvertibleSubmatrix m₀ n q (fun i ↦ (samples (Fin.castAdd m' i)).1) with
  | none => infer_instance
  | some idx =>
      have _ : Countable (gridLattice n q) :=
        TopologicalSpace.separableSpace_iff_countable.mp inferInstance
      exact isProbabilityMeasure_map' _ (measurable_of_countable _)

private lemma measurable_compositeNormalFormKernel_branch {m₀ m' n q : ℕ} [NeZero q]
    (s : ℝ) (hs : 0 < s) (A₀ : Fin m₀ → Fin n → ZMod q)
    (S : Set (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle))) (hS : MeasurableSet S) :
    Measurable fun samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle ↦
      match extractInvertibleSubmatrix m₀ n q A₀ with
      | none => Measure.dirac (Sum.inl ()) S
      | some idx =>
        let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
        let c : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i ↦ unitCircleRep (samples (Fin.castAdd m' (idx i))).2)
        ((ZLattice.discreteGaussian (gridLattice n q) s hs c).toMeasure.map
          fun (w : ↥(gridLattice n q)) ↦
            Sum.inr fun j : Fin m' ↦
              normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) S := by
  let L := gridLattice n q
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hdisc := measurable_discreteGaussian_toMeasure L s hs
  cases h : extractInvertibleSubmatrix m₀ n q A₀ with
  | none => exact measurable_const
  | some idx =>
      let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
      let c : (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) →
          EuclideanSpace ℝ (Fin n) :=
        fun samples ↦ WithLp.toLp 2 (fun i ↦ unitCircleRep (samples (Fin.castAdd m' (idx i))).2)
      have hc : Measurable c :=
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun i ↦
            measurable_unitCircleRep.comp (measurable_snd.comp (measurable_pi_apply _)))
      have hsum : ∀ samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle,
          ((ZLattice.discreteGaussian L s hs (c samples)).toMeasure.map fun (w : L) ↦
            Sum.inr fun j : Fin m' ↦
              normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) S =
            ∑' w : L, (ZLattice.discreteGaussian L s hs (c samples)) w *
              S.indicator 1 (Sum.inr fun j : Fin m' ↦
                normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) := by
        intro samples
        have hf : Measurable (fun w : L ↦ Sum.inr (α := Unit) fun j : Fin m' ↦
            normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) :=
          measurable_of_countable _
        rw [Measure.map_apply hf hS, ← lintegral_indicator_one (hf hS), lintegral_countable']
        simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
        refine tsum_congr fun w ↦ ?_
        classical
        simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
      rw [show (fun samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle ↦
          ((ZLattice.discreteGaussian (gridLattice n q) s hs
              (WithLp.toLp 2 fun i ↦
                unitCircleRep (samples (Fin.castAdd m' (idx i))).2)).toMeasure.map
            fun (w : ↥(gridLattice n q)) ↦
              Sum.inr fun j : Fin m' ↦
                normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) S) =
          fun samples ↦ ∑' w : L, (ZLattice.discreteGaussian L s hs (c samples)) w *
            S.indicator 1 (Sum.inr fun j : Fin m' ↦
              normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) from
        funext hsum]
      refine Measurable.tsum fun w ↦ ?_
      have hm1 : Measurable (fun samples ↦ (ZLattice.discreteGaussian L s hs (c samples)) w) := by
        have := (Measure.measurable_coe (measurableSet_singleton w)).comp (hdisc.comp hc)
        simpa only [Function.comp_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)] using this
      have hf_w : Measurable (fun samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle ↦
          Sum.inr (α := Unit) fun j : Fin m' ↦
            normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) :=
        measurable_inr.comp (measurable_pi_iff.mpr fun j ↦
          (measurable_normalFormSample Abar (gridMod q w.val)).comp (measurable_pi_apply _))
      exact hm1.mul (measurable_one.indicator (hf_w hS))

/-- Measurability of `compositeNormalFormKernel`. -/
theorem measurable_compositeNormalFormKernel {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s) :
    Measurable (compositeNormalFormKernel (m₀ := m₀) (m' := m') (n := n) (q := q) s hs) := by
  let prefixA : (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) →
      Fin m₀ → Fin n → ZMod q := fun samples i ↦ (samples (Fin.castAdd m' i)).1
  have hprefixA : Measurable prefixA :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply _)
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hsum_A : ∀ samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle,
      compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs samples S =
        ∑ A₀ : Fin m₀ → Fin n → ZMod q,
          if prefixA samples = A₀ then
            (match extractInvertibleSubmatrix m₀ n q A₀ with
            | none => Measure.dirac (Sum.inl ()) S
            | some idx =>
              let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
              let c : EuclideanSpace ℝ (Fin n) :=
                WithLp.toLp 2 (fun i ↦ unitCircleRep (samples (Fin.castAdd m' (idx i))).2)
              ((ZLattice.discreteGaussian (gridLattice n q) s hs c).toMeasure.map
                fun (w : ↥(gridLattice n q)) ↦
                  Sum.inr fun j : Fin m' ↦
                    normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) S)
          else 0 := fun samples ↦ by
    rw [Finset.sum_ite_eq]
    cases h : extractInvertibleSubmatrix m₀ n q (fun i ↦ (samples (Fin.castAdd m' i)).1) <;>
      simp [compositeNormalFormKernel, prefixA, h]
  simp_rw [hsum_A]
  refine Finset.measurable_sum _ fun A₀ _ ↦ ?_
  have hmeasSet : MeasurableSet {samples | prefixA samples = A₀} :=
    hprefixA (measurableSet_singleton A₀)
  exact Measurable.ite hmeasSet
    (measurable_compositeNormalFormKernel_branch s hs A₀ S hS) measurable_const

private lemma isProbabilityMeasure_lweSecretMixture (m' q : ℕ) [NeZero q] {n : ℕ}
    (secretPMF : PMF (Fin n → ZMod q)) (α : ℝ) :
    IsProbabilityMeasure (lweSecretMixture m' q secretPMF α) := by
  refine ⟨?_⟩
  rw [lweSecretMixture,
    Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp

private lemma bind_pi_prefix_suffix_sum {m₀ m' n q : ℕ} [NeZero q] {β Y : Type*}
    [MeasurableSpace β] [MeasurableSpace Y]
    (ν₀ : Measure β) [IsProbabilityMeasure ν₀]
    (ψ : (Fin n → ZMod q) → β → UnitAddCircle)
    (hψ : ∀ a, Measurable (ψ a))
    (K : (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) → Measure Y)
    (hK : Measurable K) :
    let μ₀ := ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod ν₀).map
      (fun p ↦ (p.1, ψ p.1 p.2))
    (Measure.pi fun _ : Fin (m₀ + m') ↦ μ₀).bind K =
      ∑ A₀ : Fin m₀ → Fin n → ZMod q,
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) •
          (((Measure.pi fun _ : Fin m₀ ↦ ν₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀)).bind
            fun p ↦ K (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2)) := by
  intro μ₀
  have hφ : Measurable (fun p : (Fin n → ZMod q) × β ↦ (p.1, ψ p.1 p.2)) :=
    measurable_fst.prodMk (measurable_uncurry_of_countable ψ hψ)
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map' _ hφ
  have hpre_pi : Measure.pi (fun _ : Fin m₀ ↦ μ₀) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure).prod
        (Measure.pi fun _ : Fin m₀ ↦ ν₀)).map
          (fun p i ↦ (p.1 i, ψ (p.1 i) (p.2 i))) := by
    have hpack : Measurable (fun p : (Fin m₀ → Fin n → ZMod q) × (Fin m₀ → β) ↦
        fun i : Fin m₀ ↦ (p.1 i, p.2 i)) :=
      measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    have hmap_φ : Measurable (fun (s : Fin m₀ → (Fin n → ZMod q) × β) (i : Fin m₀) ↦
        ((s i).1, ψ (s i).1 (s i).2)) :=
      measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)
    rw [← Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable),
      map_pi_prod _ ν₀ m₀, pi_uniformOfFintype_eq, Measure.map_map hmap_φ hpack]
    rfl
  have hm_pre : Measurable (fun p : (Fin m₀ → Fin n → ZMod q) × (Fin m₀ → β) ↦
      fun i : Fin m₀ ↦ (p.1 i, ψ (p.1 i) (p.2 i))) :=
    measurable_pi_iff.mpr fun i ↦ by
      have hfun : (fun p : (Fin m₀ → Fin n → ZMod q) × (Fin m₀ → β) ↦ ψ (p.1 i) (p.2 i)) =
          Function.uncurry ψ ∘ fun p ↦ (p.1 i, p.2 i) := rfl
      refine ((measurable_pi_apply i).comp measurable_fst).prodMk ?_
      rw [hfun]
      exact (measurable_uncurry_of_countable ψ hψ).comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
  have hm_app : Measurable (fun q : (Fin m₀ → (Fin n → ZMod q) × UnitAddCircle) ×
      (Fin m' → (Fin n → ZMod q) × UnitAddCircle) ↦ Fin.append q.1 q.2) := by
    rw [measurable_pi_iff]
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa [Fin.append_left, Function.comp_def] using (measurable_pi_apply i).comp measurable_fst
    · simpa [Fin.append_right, Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
  have hm_tot : Measurable (fun q : (Fin m₀ → Fin n → ZMod q) ×
      ((Fin m₀ → β) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) ↦
      Fin.append (fun i ↦ (q.1 i, ψ (q.1 i) (q.2.1 i))) q.2.2) :=
    hm_app.comp ((hm_pre.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))
  have hcomp :
      Measure.pi (fun _ : Fin (m₀ + m') ↦ μ₀) =
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure.prod
          ((Measure.pi fun _ : Fin m₀ ↦ ν₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀))).map
            (fun q ↦ Fin.append (fun i ↦ (q.1 i, ψ (q.1 i) (q.2.1 i))) q.2.2) := by
    conv_lhs =>
      rw [map_split_pi μ₀, hpre_pi, ← Measure.map_id (μ := Measure.pi fun _ : Fin m' ↦ μ₀),
        Measure.map_prod_map _ _ hm_pre measurable_id,
        Measure.map_map hm_app (hm_pre.prodMap measurable_id)]
    conv_rhs =>
      rw [← Measure.prodAssoc_prod (μ := (Cslib.Probability.PMF.uniformOfFintype _).toMeasure)
          (ν := Measure.pi fun _ : Fin m₀ ↦ ν₀) (τ := Measure.pi fun _ : Fin m' ↦ μ₀),
        Measure.map_map hm_tot MeasurableEquiv.prodAssoc.measurable]
    rfl
  rw [hcomp, Measure.bind_map hm_tot.aemeasurable hK.aemeasurable]
  exact bind_uniform_prod_eq_sum _ _ (hK.comp hm_tot)

private lemma abortProb_le_one (m₀ n q : ℕ) [NeZero q] : abortProb m₀ n q ≤ 1 := by
  dsimp only [abortProb]
  calc (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
        {A | extractInvertibleSubmatrix m₀ n q A = none}
      ≤ (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
          Set.univ := OuterMeasure.mono _ (Set.subset_univ _)
    _ = 1 := by
        rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
        exact PMF.tsum_coe _

private lemma abortProb_eq_card_mul (m₀ n q : ℕ) [NeZero q] :
    abortProb m₀ n q =
      ((Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
        extractInvertibleSubmatrix m₀ n q A₀ = none).card : ℝ≥0∞) *
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹ : ℝ≥0∞) := by
  have hne : (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin m₀ → Fin n → ZMod q) ≠ 0)
  dsimp only [abortProb]
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← Finset.sum_filter]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma sum_abort_and_good {m₀ n q : ℕ} [NeZero q] {α : Type*} [MeasurableSpace α]
    (μGood : (Fin m₀ → Fin n → ZMod q) → Measure (Unit ⊕ α)) (μNone : Measure (Unit ⊕ α))
    (hGood : ∀ A₀, extractInvertibleSubmatrix m₀ n q A₀ ≠ none → μGood A₀ = μNone) :
    (∑ A₀ : Fin m₀ → Fin n → ZMod q,
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) •
          (if extractInvertibleSubmatrix m₀ n q A₀ = none then Measure.dirac (Sum.inl ())
          else μGood A₀)) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) + (1 - abortProb m₀ n q) • μNone := by
  classical
  let w : ℝ≥0 := (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹
  have hne : (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Fin m₀ → Fin n → ZMod q) ≠ 0)
  have hw : (w : ℝ≥0∞) = (((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0) : ℝ≥0∞))⁻¹ := by
    dsimp only [w]; rw [ENNReal.coe_inv hne]
  let bad : Finset (Fin m₀ → Fin n → ZMod q) :=
    Finset.univ.filter fun A₀ ↦ extractInvertibleSubmatrix m₀ n q A₀ = none
  let good : Finset (Fin m₀ → Fin n → ZMod q) :=
    Finset.univ.filter fun A₀ ↦ extractInvertibleSubmatrix m₀ n q A₀ ≠ none
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin m₀ → Fin n → ZMod q))
    (fun A₀ ↦ extractInvertibleSubmatrix m₀ n q A₀ = none)
    (fun A₀ ↦ w • (if extractInvertibleSubmatrix m₀ n q A₀ = none then
      Measure.dirac (Sum.inl ()) else μGood A₀))).symm
  have h1 : ∑ A₀ ∈ bad, w • (if extractInvertibleSubmatrix m₀ n q A₀ = none then
      Measure.dirac (Sum.inl ()) else μGood A₀) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) := by
    have hcongr : ∀ A₀ ∈ bad, w • (if extractInvertibleSubmatrix m₀ n q A₀ = none then
        Measure.dirac (Sum.inl ()) else μGood A₀) = w • Measure.dirac (Sum.inl ()) := by
      intro A₀ hA₀; simp only [bad, Finset.mem_filter] at hA₀; simp [hA₀.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← smul_assoc, nsmul_eq_mul]
    change (((bad.card : ℝ≥0) * w : ℝ≥0) : ℝ≥0∞) • Measure.dirac (Sum.inl ()) = _
    push_cast; rw [abortProb_eq_card_mul, ← hw]
  have h2 : ∑ A₀ ∈ good, w • (if extractInvertibleSubmatrix m₀ n q A₀ = none then
      Measure.dirac (Sum.inl ()) else μGood A₀) = (1 - abortProb m₀ n q) • μNone := by
    have hcongr : ∀ A₀ ∈ good, w • (if extractInvertibleSubmatrix m₀ n q A₀ = none then
        Measure.dirac (Sum.inl ()) else μGood A₀) = w • μNone := by
      intro A₀ hA₀; simp only [good, Finset.mem_filter] at hA₀; simp [hA₀.2, hGood A₀ hA₀.2]
    have hcomp : good.card + bad.card = Fintype.card (Fin m₀ → Fin n → ZMod q) := by
      rw [← Finset.card_univ, add_comm]
      exact Finset.card_filter_add_card_filter_not
        (fun A₀ : Fin m₀ → Fin n → ZMod q ↦ extractInvertibleSubmatrix m₀ n q A₀ = none)
    have htot : (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0∞) * (w : ℝ≥0∞) = 1 := by
      rw [hw, ENNReal.coe_natCast]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)
    have hcoeff : (good.card : ℝ≥0∞) * (w : ℝ≥0∞) = 1 - abortProb m₀ n q := by
      have hsum : (good.card : ℝ≥0∞) * w + (bad.card : ℝ≥0∞) * w = 1 := by
        rw [← add_mul, ← Nat.cast_add, hcomp, htot]
      have hne_top : abortProb m₀ n q ≠ ⊤ := by
        rw [abortProb_eq_card_mul, ← hw]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
      exact ENNReal.eq_sub_of_add_eq hne_top (by rw [abortProb_eq_card_mul, ← hw]; exact hsum)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← smul_assoc, nsmul_eq_mul]
    change (((good.card : ℝ≥0) * w : ℝ≥0) : ℝ≥0∞) • μNone = (1 - abortProb m₀ n q) • μNone
    push_cast; rw [hcoeff]
  exact hsplit.trans (by rw [h1, h2])

private lemma unif_good_branch_eq {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx) :
    (((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).prod
        (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q)).bind
      fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
        (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2)) =
      (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q).map Sum.inr := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  let L := gridLattice n q
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
  have hAbar : IsUnit Abar.det := (isUnit_det_of_extractInvertibleSubmatrix A₀ hsome).2.2
  have hkern_eq : ∀ p : (Fin m₀ → UnitAddCircle) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle),
      compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
        (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2) =
      ((ZLattice.discreteGaussian L s hs
          (WithLp.toLp 2 fun i ↦ unitCircleRep (p.1 (idx i)))).toMeasure).map
        (fun w ↦ Sum.inr fun j : Fin m' ↦ normalFormSample Abar (gridMod q w.val) (p.2 j)) := by
    intro p
    dsimp only [compositeNormalFormKernel, Abar, L]
    have hA_eq : (fun i : Fin m₀ ↦ (Fin.append (fun k ↦ (A₀ k, p.1 k)) p.2 (Fin.castAdd m' i)).1) =
        A₀ := funext fun i ↦ by simp [Fin.append_left]
    simp_rw [hA_eq, hsome, Fin.append_left, Fin.append_right]
  simp_rw [hkern_eq]
  let κ : (Fin m₀ → UnitAddCircle) → Measure L := fun b₀ ↦
    (ZLattice.discreteGaussian L s hs (WithLp.toLp 2 fun i ↦ unitCircleRep (b₀ (idx i)))).toMeasure
  have hκ_meas : Measurable κ := by
    refine (measurable_discreteGaussian_toMeasure L s hs).comp ?_
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_unitCircleRep.comp (measurable_pi_apply (idx i)))
  have hκ_prob : ∀ b₀, IsProbabilityMeasure (κ b₀) := fun b₀ ↦ inferInstance
  let f : L → (Fin m' → (Fin n → ZMod q) × UnitAddCircle) →
      Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle) :=
    fun w s₁ ↦ Sum.inr fun j ↦ normalFormSample Abar (gridMod q w.val) (s₁ j)
  have hf_meas : ∀ w, Measurable (f w) := fun w ↦
    measurable_inr.comp (measurable_pi_iff.mpr fun j ↦
      (measurable_normalFormSample Abar (gridMod q w.val)).comp (measurable_pi_apply j))
  rw [bind_prod_map_kernel _ _ κ hκ_meas f hf_meas]
  have hf_eq (w : L) :
      (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q).map (f w) =
        (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q).map Sum.inr := by
    have hcomp : f w = Sum.inr ∘
        (fun s₁ (j : Fin m') ↦ normalFormSample Abar (gridMod q w.val) (s₁ j)) := rfl
    have hm1 : Measurable (fun s₁ : Fin m' → (Fin n → ZMod q) × UnitAddCircle ↦
        fun j : Fin m' ↦ normalFormSample Abar (gridMod q w.val) (s₁ j)) :=
      measurable_pi_iff.mpr fun j ↦
        (measurable_normalFormSample Abar (gridMod q w.val)).comp (measurable_pi_apply j)
    rw [hcomp, ← Measure.map_map measurable_inr hm1, Measure.pi_map_pi (fun _ ↦
      (measurable_normalFormSample Abar (gridMod q w.val)).aemeasurable)]
    simp_rw [map_normalFormSample_unif hAbar (gridMod q w.val)]
  simp_rw [hf_eq]
  have hbind_prob : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]; simp⟩
  rw [Measure.bind_const, measure_univ, one_smul]

/-- Exact uniform preservation for the composite normal-form kernel
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8): conditioned on non-abort,
the output distribution on uniform inputs is exactly `Measure.pi (fun _ ↦ unifTorusMeasure n q)`. -/
theorem bind_compositeNormalFormKernel_unif {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s) :
    (Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) •
          (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q).map Sum.inr := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  have hunif_eq : unifTorusMeasure n q =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
        (volume : Measure UnitAddCircle)).map (fun p ↦ (p.1, p.2)) := by
    change _ = Measure.map id _; rw [Measure.map_id]; rfl
  have hsum := bind_pi_prefix_suffix_sum (m₀ := m₀) (m' := m') (n := n) (q := q)
    (volume : Measure UnitAddCircle) (fun _ u ↦ u) (fun _ ↦ measurable_id)
    (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)
    (measurable_compositeNormalFormKernel s hs)
  have hmu0 : ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
      (volume : Measure UnitAddCircle)).map (fun p ↦ (p.1, p.2)) = unifTorusMeasure n q :=
    hunif_eq.symm
  rw [hmu0] at hsum
  rw [hsum]
  have hterm : ∀ A₀ : Fin m₀ → Fin n → ZMod q,
      (((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).prod
          (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q)).bind
        fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
          (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2)) =
        if extractInvertibleSubmatrix m₀ n q A₀ = none then Measure.dirac (Sum.inl ())
        else (((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).prod
            (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q)).bind
          fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
            (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2)) := fun A₀ ↦ by
    split_ifs with hnone
    · have hconst : ∀ p : (Fin m₀ → UnitAddCircle) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle),
          compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
            (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2) = Measure.dirac (Sum.inl ()) := fun p ↦ by
        dsimp only [compositeNormalFormKernel]
        have hA_eq : (fun i : Fin m₀ ↦
            (Fin.append (fun k ↦ (A₀ k, p.1 k)) p.2 (Fin.castAdd m' i)).1) = A₀ :=
          funext fun i ↦ by simp [Fin.append_left]
        rw [hA_eq, hnone]
      simp_rw [hconst, Measure.bind_const, measure_univ, one_smul]
    · rfl
  have hsum_eq :
      (∑ A₀ : Fin m₀ → Fin n → ZMod q,
          ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) •
            (((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).prod
                (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q)).bind
              fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
                (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2))) =
        ∑ A₀ : Fin m₀ → Fin n → ZMod q,
          ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) •
            (if extractInvertibleSubmatrix m₀ n q A₀ = none then Measure.dirac (Sum.inl ())
            else (((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).prod
                (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q)).bind
              fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
                (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2))) :=
    Finset.sum_congr rfl fun A₀ _ ↦ by congr 1; exact hterm A₀
  rw [hsum_eq]
  refine sum_abort_and_good _ _ fun A₀ hne ↦ ?_
  obtain ⟨idx, hsome⟩ := Option.ne_none_iff_exists'.mp hne
  exact unif_good_branch_eq s hs A₀ hsome

private lemma torusLWEMeasure_eq_map_real {n q : ℕ} [NeZero q] (secret : Fin n → ZMod q)
    (α : ℝ) :
    torusLWEMeasure q secret α =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
        (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal))).map
          (fun p ↦ (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) +
            (p.2 : UnitAddCircle))) := by
  let ψ : (Fin n → ZMod q) × UnitAddCircle → (Fin n → ZMod q) × UnitAddCircle :=
    fun p ↦ (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) + p.2)
  have hψ : Measurable ψ :=
    Measurable.prodMk measurable_fst
      (((measurable_of_countable (f := fun a : Fin n → ZMod q ↦
        (↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) :
          UnitAddCircle))).comp measurable_fst).add measurable_snd)
  have hcoe : Measurable (fun x : ℝ ↦ (x : UnitAddCircle)) :=
    (AddCircle.continuous_mk' 1).measurable
  dsimp only [torusLWEMeasure, torusGaussian]
  rw [← Measure.map_id (μ := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure),
    Measure.map_prod_map _ _ measurable_id hcoe, Measure.map_map hψ (measurable_id.prodMap hcoe),
    Measure.map_id]
  rfl

private lemma shift_discreteGaussian_center {m₀ n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (A₀ : Fin m₀ → Fin n → ZMod q) (idx : Fin n → Fin m₀)
    (e₀ : Fin m₀ → ℝ) :
    let ψ : (Fin n → ZMod q) → ℝ → UnitAddCircle := fun a e ↦
      ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) + (e : UnitAddCircle)
    let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
    let k : Fin n → ℤ := fun i ↦ (exists_int_unitCircleRep_coe
      (((∑ j : Fin n, (Abar i j).val * (secret j).val : ℕ) : ℝ) / (q : ℝ) +
        e₀ (idx i))).choose
    let shiftVec : Fin n → ℤ := fun i ↦
      ((∑ j : Fin n, (Abar i j).val * (secret j).val : ℕ) : ℤ) + (q : ℤ) * k i
    let shift : ↥(gridLattice n q) :=
      ⟨fracVecLin q shiftVec, (ModulusSwitch.mem_gridLattice_iff (q := q) _).mpr ⟨shiftVec, rfl⟩⟩
    WithLp.toLp 2 (fun i ↦ unitCircleRep (ψ (A₀ (idx i)) (e₀ (idx i)))) =
      (WithLp.toLp 2 fun i ↦ e₀ (idx i)) + shift.val := by
  intro ψ Abar k shiftVec shift
  ext i
  have hk := (exists_int_unitCircleRep_coe
    (((∑ j : Fin n, (Abar i j).val * (secret j).val : ℕ) : ℝ) / (q : ℝ) +
      e₀ (idx i))).choose_spec
  have hψ_eq : ψ (A₀ (idx i)) (e₀ (idx i)) =
      ↑(((∑ j : Fin n, (Abar i j).val * (secret j).val : ℕ) : ℝ) / (q : ℝ) + e₀ (idx i)) := by
    dsimp only [ψ, Abar, Matrix.of_apply]
    rw [AddCircle.coe_add]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hsh : shift.val.ofLp i =
      ((∑ j : Fin n, (Abar i j).val * (secret j).val : ℕ) : ℝ) / (q : ℝ) + (k i : ℝ) := by
    dsimp only [shift, fracVecLin, shiftVec]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul, toVecℤ]
    push_cast
    field_simp [hq0]
  change unitCircleRep (ψ (A₀ (idx i)) (e₀ (idx i))) =
    (WithLp.toLp 2 fun i ↦ e₀ (idx i)).ofLp i + shift.val.ofLp i
  rw [hψ_eq, hk, hsh]
  simp only
  ring

private lemma compositeNormalFormKernel_lwe_branch_eq {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx)
    (p : (Fin m₀ → ℝ) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :
    let ψ : (Fin n → ZMod q) → ℝ → UnitAddCircle := fun a e ↦
      ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) + (e : UnitAddCircle)
    let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
    compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
        (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2) =
      ((ZLattice.discreteGaussian (gridLattice n q) s hs
          (WithLp.toLp 2 fun i ↦ p.1 (idx i))).toMeasure).map
        (fun w' ↦ Sum.inr fun j : Fin m' ↦
          normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (p.2 j)) := by
  intro ψ Abar
  let L := gridLattice n q
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  dsimp only [compositeNormalFormKernel, Abar, L]
  have hA_eq : (fun i : Fin m₀ ↦
      (Fin.append (fun k ↦ (A₀ k, ψ (A₀ k) (p.1 k))) p.2 (Fin.castAdd m' i)).1) = A₀ :=
    funext fun i ↦ by simp [Fin.append_left]
  simp_rw [hA_eq, hsome, Fin.append_left, Fin.append_right]
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ p.1 (idx i)
  let k : Fin n → ℤ := fun i ↦
    (exists_int_unitCircleRep_coe
      (((∑ j : Fin n, (Abar i j).val * (secret j).val : ℕ) : ℝ) / (q : ℝ) + p.1 (idx i))).choose
  let shiftVec : Fin n → ℤ := fun i ↦
    ((∑ j : Fin n, (Abar i j).val * (secret j).val : ℕ) : ℤ) + (q : ℤ) * k i
  let shift : L :=
    ⟨fracVecLin q shiftVec, (ModulusSwitch.mem_gridLattice_iff (q := q) _).mpr ⟨shiftVec, rfl⟩⟩
  have hc_eq := shift_discreteGaussian_center secret A₀ idx p.1
  dsimp only at hc_eq
  rw [hc_eq, ← ZLattice.map_add_discreteGaussian L s hs x₀ shift,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1; funext w'
  have hmod_eq : gridMod q (w' + shift).val = gridMod q w'.val + Abar *ᵥ secret := by
    change gridMod q (w'.val + fracVecLin q shiftVec) = gridMod q w'.val + Abar *ᵥ secret
    rw [gridMod_add_fracVecLin w' shiftVec]
    congr 1; funext i
    dsimp only [shiftVec, Matrix.mulVec, dotProduct]
    push_cast
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  dsimp only [Function.comp_def]
  dsimp only [Abar] at hmod_eq ⊢
  simp_rw [hmod_eq]

private lemma lwe_good_branch_eq {m₀ m' n q : ℕ} [NeZero q] (secret : Fin n → ZMod q)
    (α s : ℝ) (hα : 0 < α) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx) :
    let ψ : (Fin n → ZMod q) → ℝ → UnitAddCircle := fun a e ↦
      ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) + (e : UnitAddCircle)
    (((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).prod
        (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q secret α)).bind
      fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
        (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2)) =
      (gaussianAddDiscreteMeasure (gridLattice n q) α s hα hs).bind
        fun w' ↦ (Measure.pi fun _ : Fin m' ↦
          torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr := by
  intro ψ
  let L := gridLattice n q
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hspec := isUnit_det_of_extractInvertibleSubmatrix A₀ hsome
  have hidx : Function.Injective idx := hspec.2.1
  let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of (fun i ↦ A₀ (idx i))
  have hAbar : IsUnit Abar.det := hspec.2.2
  have hbr : ∀ p : (Fin m₀ → ℝ) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle),
      compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
        (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2) =
      ((ZLattice.discreteGaussian L s hs (WithLp.toLp 2 fun i ↦ p.1 (idx i))).toMeasure).map
        (fun w' ↦ Sum.inr fun j : Fin m' ↦
          normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (p.2 j)) :=
    fun p ↦ compositeNormalFormKernel_lwe_branch_eq secret s hs A₀ hsome p
  simp_rw [hbr]
  let κ : (Fin m₀ → ℝ) → Measure L := fun e₀ ↦
    (ZLattice.discreteGaussian L s hs (WithLp.toLp 2 fun i ↦ e₀ (idx i))).toMeasure
  have hκ_meas : Measurable κ :=
    (measurable_discreteGaussian_toMeasure L s hs).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)))
  let f : L → (Fin m' → (Fin n → ZMod q) × UnitAddCircle) →
      Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle) :=
    fun w' s₁ ↦ Sum.inr fun j ↦ normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (s₁ j)
  have hf_meas : ∀ w', Measurable (f w') := fun w' ↦
    measurable_inr.comp (measurable_pi_iff.mpr fun j ↦
      (measurable_normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret)).comp
        (measurable_pi_apply j))
  rw [bind_prod_map_kernel _ _ κ hκ_meas f hf_meas]
  have hfirst :
      ((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).bind κ) =
        gaussianAddDiscreteMeasure L α s hα hs := by
    have hproj : Measurable (fun e₀ : Fin m₀ → ℝ ↦ fun i : Fin n ↦ e₀ (idx i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)
    have htoLp : Measurable (WithLp.toLp (2 : ℝ≥0∞) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    have hm_gauss : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (ZLattice.discreteGaussian L s hs x).toMeasure) :=
      measurable_discreteGaussian_toMeasure L s hs
    have hb :
        ((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).bind κ) =
          ((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map
            (WithLp.toLp 2 ∘ fun e₀ : Fin m₀ → ℝ ↦ fun i : Fin n ↦ e₀ (idx i))).bind
            (fun x ↦ (ZLattice.discreteGaussian L s hs x).toMeasure) := by
      change ((fun x ↦ (ZLattice.discreteGaussian L s hs x).toMeasure) ∘
          (WithLp.toLp 2 ∘ fun e₀ : Fin m₀ → ℝ ↦ fun i : Fin n ↦ e₀ (idx i))) ∘ₘ _ = _
      exact (Measure.bind_map (htoLp.comp hproj).aemeasurable hm_gauss.aemeasurable).symm
    rw [hb, ← Measure.map_map htoLp hproj, map_proj_injective_pi _ hidx,
      ← continuousGaussianMeasure_eq_map_toLp n hα]
    rfl
  have hsecond (w' : L) :
      (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q secret α).map (f w') =
        (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr := by
    have hcomp : f w' = Sum.inr ∘ (fun s₁ (j : Fin m') ↦
        normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (s₁ j)) := rfl
    have hm1 : Measurable (fun s₁ : Fin m' → (Fin n → ZMod q) × UnitAddCircle ↦
        fun j : Fin m' ↦ normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (s₁ j)) :=
      measurable_pi_iff.mpr fun j ↦
        (measurable_normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret)).comp
          (measurable_pi_apply j)
    rw [hcomp, ← Measure.map_map measurable_inr hm1, Measure.pi_map_pi (fun _ ↦
      (measurable_normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret)).aemeasurable)]
    simp_rw [map_normalFormSample_torusLWEMeasure hAbar secret (gridMod q w'.val) α]
  dsimp only [L] at hfirst ⊢
  rw [hfirst]
  simp_rw [hsecond]

private lemma lweSecretMixture_normalForm_eq_bind {m' n q : ℕ} [NeZero q] (α s : ℝ)
    (hα : 0 < α) (hs : 0 < s) :
    let hβ : 0 < √(α ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
    let hσ : 0 < (q : ℝ) * √(α ^ 2 + s ^ 2) :=
      mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) hβ
    (lweSecretMixture m' q (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α).map
        (Sum.inr (α := Unit)) =
      (ZLattice.discreteGaussian (gridLattice n q) √(α ^ 2 + s ^ 2) hβ 0).toMeasure.bind
        fun w' ↦ (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map
          (Sum.inr (α := Unit)) := by
  intro hβ hσ
  let L := gridLattice n q
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hm_lwe : Measurable (fun z : Fin n → ZMod q ↦
      Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q z α) := measurable_of_countable _
  rw [lweSecretMixture, ← map_gridMod_discreteGaussian_gridLattice √(α ^ 2 + s ^ 2) hβ,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_bind hm_lwe.aemeasurable measurable_inr.aemeasurable,
    Measure.bind_map (measurable_of_countable _).aemeasurable
      ((Measure.measurable_of_measurable_coe _ fun _ _ ↦ measurable_of_countable _).aemeasurable)]

/-- Composite-modulus LWE normal-form closeness ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 2.12, pp. 7–8): for `0 < ε ≤ 1 / 2` and `η_ε(q⁻¹ ℤⁿ) ≤ s`, conditioned on non-abort,
the output on `torusLWEMeasure q secret α` samples lies within full-L¹ total variation
`(1 - pFail) * (16 * ε) ≤ 16 * ε` (half-L¹ distance `≤ 8 * ε`) of `lweSecretMixture` with secret
`D_{ℤⁿ, q √(α² + s²)} mod q`. -/
private lemma lwe_bind_branch_eq {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α s : ℝ) (hα : 0 < α) (hs : 0 < s) :
    let L := gridLattice n q
    let branchLWE : (Fin m₀ → Fin n → ZMod q) →
        Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) := fun A₀ ↦
      if extractInvertibleSubmatrix m₀ n q A₀ = none then Measure.dirac (Sum.inl ())
      else (gaussianAddDiscreteMeasure L α s hα hs).bind
        fun w' ↦ (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map
          (Sum.inr (α := Unit))
    (Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs) =
      ∑ A₀ : Fin m₀ → Fin n → ZMod q,
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) • branchLWE A₀ := by
  intro L branchLWE
  let ψ : (Fin n → ZMod q) → ℝ → UnitAddCircle :=
    fun a e ↦ ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / (q : ℝ)) +
      (e : UnitAddCircle)
  have hψ : ∀ a, Measurable (ψ a) := fun a ↦
    measurable_const.add (AddCircle.continuous_mk' 1).measurable
  have hsum := bind_pi_prefix_suffix_sum (m₀ := m₀) (m' := m') (n := n) (q := q)
    (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)) ψ hψ
    (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)
    (measurable_compositeNormalFormKernel s hs)
  have hmu0 :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
        (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal))).map (fun p ↦ (p.1, ψ p.1 p.2)) =
        torusLWEMeasure q secret α := (torusLWEMeasure_eq_map_real secret α).symm
  rw [hmu0] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun A₀ _ ↦ ?_
  congr 1
  dsimp only [branchLWE]
  split_ifs with hnone
  · have hconst : ∀ p : (Fin m₀ → ℝ) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle),
        compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
          (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2) = Measure.dirac (Sum.inl ()) :=
      fun p ↦ by
        dsimp only [compositeNormalFormKernel]
        have hA_eq : (fun i : Fin m₀ ↦
            (Fin.append (fun k ↦ (A₀ k, ψ (A₀ k) (p.1 k))) p.2 (Fin.castAdd m' i)).1) = A₀ :=
          funext fun i ↦ by simp [Fin.append_left]
        rw [hA_eq, hnone]
    simp_rw [hconst, Measure.bind_const, measure_univ, one_smul]
  · obtain ⟨idx, hsome⟩ := Option.ne_none_iff_exists'.mp hnone
    exact lwe_good_branch_eq secret α s hα hs A₀ hsome

private lemma sum_good_weight_eq_one_sub_abort (m₀ n q : ℕ) [NeZero q] :
    let w : ℝ≥0 := (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹
    (∑ A₀ : Fin m₀ → Fin n → ZMod q,
        (w : ℝ) * (if extractInvertibleSubmatrix m₀ n q A₀ = none then (0 : ℝ) else 1)) =
      1 - (abortProb m₀ n q).toReal := by
  classical
  intro w
  let bad := Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
    extractInvertibleSubmatrix m₀ n q A₀ = none
  let good := Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
    extractInvertibleSubmatrix m₀ n q A₀ ≠ none
  have hz : ∑ A₀ ∈ bad,
      (w : ℝ) * (if extractInvertibleSubmatrix m₀ n q A₀ = none then (0 : ℝ) else 1) = 0 := by
    refine Finset.sum_eq_zero fun A₀ hA₀ ↦ ?_
    simp only [bad, Finset.mem_filter] at hA₀; simp [hA₀.2]
  have hnz : ∑ A₀ ∈ good,
      (w : ℝ) * (if extractInvertibleSubmatrix m₀ n q A₀ = none then (0 : ℝ) else 1) =
      (good.card : ℝ) * (w : ℝ) := by
    have hc : ∀ A₀ ∈ good,
        (w : ℝ) * (if extractInvertibleSubmatrix m₀ n q A₀ = none then (0 : ℝ) else 1) =
          (w : ℝ) := fun A₀ hA₀ ↦ by
      simp only [good, Finset.mem_filter] at hA₀; simp [hA₀.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m₀ → Fin n → ZMod q))
    (fun A₀ ↦ extractInvertibleSubmatrix m₀ n q A₀ = none), hz, zero_add]
  change (∑ A₀ ∈ good, _) = _
  rw [hnz]
  have hbad : (abortProb m₀ n q).toReal = (bad.card : ℝ) * (w : ℝ) := by
    rw [abortProb_eq_card_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.coe_toReal, NNReal.coe_natCast]
    rfl
  have hcomp : good.card + bad.card = Fintype.card (Fin m₀ → Fin n → ZMod q) := by
    rw [← Finset.card_univ, add_comm]
    exact Finset.card_filter_add_card_filter_not
      (fun A₀ : Fin m₀ → Fin n → ZMod q ↦ extractInvertibleSubmatrix m₀ n q A₀ = none)
  have htot : (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ) * (w : ℝ) = 1 := by
    dsimp only [w]; simp only [NNReal.coe_inv, NNReal.coe_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  linarith [show (good.card : ℝ) * (w : ℝ) + (bad.card : ℝ) * (w : ℝ) = 1 by
    rw [← add_mul, ← Nat.cast_add, hcomp, htot]]

/-- BLPRS13 Composite-Modulus LWE Normal Form ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 2.12, pp. 7–8): running `compositeNormalFormKernel` on `m₀ + m'` torus-LWE samples with
uniform secret produces an output within total variation distance `(1 - abortProb) * (16 * ε)` of
the mixture that aborts with probability `abortProb` and otherwise outputs `m'` LWE samples with
secret distributed as `D_{ℤⁿ, q √(α² + s²)} mod q`. -/
theorem tvDist_bind_compositeNormalFormKernel_lwe_le {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α s ε : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ s) :
    let hσ : 0 < (q : ℝ) * √(α ^ 2 + s ^ 2) :=
      mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Real.sqrt_pos.mpr (by positivity))
    let νIdeal : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) •
          (lweSecretMixture m' q
            (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α).map Sum.inr
    tvDist ((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)) νIdeal ≤
      (1 - (abortProb m₀ n q).toReal) * (16 * ε) := by
  classical
  intro hσ νIdeal
  let L := gridLattice n q
  have _ : Countable L := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have hβ : 0 < √(α ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  let w : ℝ≥0 := (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹
  let μIdeal := (lweSecretMixture m' q
    (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α).map (Sum.inr (α := Unit))
  let branchLWE : (Fin m₀ → Fin n → ZMod q) →
      Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) := fun A₀ ↦
    if extractInvertibleSubmatrix m₀ n q A₀ = none then Measure.dirac (Sum.inl ())
    else (gaussianAddDiscreteMeasure L α s hα hs).bind
      fun w' ↦ (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr
  let branchId : (Fin m₀ → Fin n → ZMod q) →
      Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) := fun A₀ ↦
    if extractInvertibleSubmatrix m₀ n q A₀ = none then Measure.dirac (Sum.inl ())
    else μIdeal
  have _ : IsProbabilityMeasure
      (lweSecretMixture m' q (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α) :=
    isProbabilityMeasure_lweSecretMixture m' q _ α
  have hprob_LWE : ∀ A₀, IsProbabilityMeasure (branchLWE A₀) := fun A₀ ↦ by
    dsimp only [branchLWE]
    split_ifs
    · infer_instance
    · refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
      simp
  have hprob_Id : ∀ A₀, IsProbabilityMeasure (branchId A₀) := fun A₀ ↦ by
    dsimp only [branchId]
    split_ifs
    · infer_instance
    · exact isProbabilityMeasure_map' _ measurable_inr
  have htv_branch : ∀ A₀ : Fin m₀ → Fin n → ZMod q,
      tvDist (branchLWE A₀) (branchId A₀) ≤
        if extractInvertibleSubmatrix m₀ n q A₀ = none then 0 else 16 * ε := fun A₀ ↦ by
    dsimp only [branchLWE, branchId]
    split_ifs with hnone
    · simp [tvDist_self]
    · have hId_bind : μIdeal =
          (ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure.bind
            fun w' ↦ (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map
              (Sum.inr (α := Unit)) :=
        lweSecretMixture_normalForm_eq_bind α s hα hs
      rw [hId_bind]
      have hκ_prob : ∀ w' : L, IsProbabilityMeasure
          ((Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map
            (Sum.inr (α := Unit))) :=
        fun w' ↦ isProbabilityMeasure_map' _ measurable_inr
      exact (tvDist_bind_left_le _ _ _ (measurable_of_countable _)).trans
        (tvDist_gaussianAddDiscreteMeasure_le L α s ε hα hs hε hε_le hη)
  have hRHS_eq : νIdeal = ∑ A₀ : Fin m₀ → Fin n → ZMod q, w • branchId A₀ := by
    dsimp only [νIdeal, μIdeal]
    exact (sum_abort_and_good (fun _ ↦ μIdeal) μIdeal (fun _ _ ↦ rfl)).symm
  rw [lwe_bind_branch_eq secret α s hα hs, hRHS_eq]
  calc tvDist (∑ A₀, w • branchLWE A₀) (∑ A₀, w • branchId A₀)
      ≤ ∑ A₀ : Fin m₀ → Fin n → ZMod q,
          ((w : ℝ) * tvDist (branchLWE A₀) (branchId A₀) +
            |(w : ℝ) - (w : ℝ)| * (branchId A₀).real Set.univ) :=
        tvDist_finsetSum_smul_le Finset.univ _ _ _ _
    _ ≤ ∑ A₀ : Fin m₀ → Fin n → ZMod q,
          (w : ℝ) * (if extractInvertibleSubmatrix m₀ n q A₀ = none then 0 else 16 * ε) := by
        simp only [sub_self, abs_zero, zero_mul, add_zero]
        gcongr with A₀
        exact htv_branch A₀
    _ = (∑ A₀ : Fin m₀ → Fin n → ZMod q,
          (w : ℝ) * (if extractInvertibleSubmatrix m₀ n q A₀ = none then (0 : ℝ) else 1)) *
          (16 * ε) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A₀ _ ↦ ?_
        split_ifs <;> ring
    _ = (1 - (abortProb m₀ n q).toReal) * (16 * ε) := by
        rw [sum_good_weight_eq_one_sub_abort m₀ n q]

/-- Self-parameter specialization (`s = α`) of `tvDist_bind_compositeNormalFormKernel_lwe_le`,
yielding secret law `D_{ℤⁿ, √2 q α} mod q` ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 2.12, p. 8). -/
theorem tvDist_bind_compositeNormalFormKernel_lwe_self_le {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ α) :
    let hσ : 0 < √2 * (q : ℝ) * α :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Nat.cast_pos.mpr (NeZero.pos q))) hα
    let νIdeal : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) •
          (lweSecretMixture m' q
            (normalFormSecretPMF n q (√2 * (q : ℝ) * α) hσ) α).map Sum.inr
    tvDist ((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') α hα)) νIdeal ≤
      (1 - (abortProb m₀ n q).toReal) * (16 * ε) := by
  have h := tvDist_bind_compositeNormalFormKernel_lwe_le (m₀ := m₀) (m' := m')
    secret α α ε hα hα hε hε_le hη
  simpa only [normalFormSecretPMF_self_eq hα] using h

private lemma integral_abort_good_mixture {m₀ m' n q : ℕ} [NeZero q]
    (D : (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc (0 : ℝ) 1)
    (M : Measure (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure M] :
    ∫ o, Sum.elim (fun _ : Unit ↦ (0 : ℝ)) D o ∂(abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) • M.map Sum.inr) =
      (1 - (abortProb m₀ n q).toReal) * ∫ y, D y ∂M := by
  let D_opt : Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ := Sum.elim (fun _ ↦ 0) D
  have hD_opt_meas : Measurable D_opt := Measurable.sumElim measurable_const hD_meas
  have hD_opt_01 : ∀ o, D_opt o ∈ Set.Icc (0 : ℝ) 1 := fun o ↦ by
    cases o with | inl _ => simp [D_opt] | inr y => exact hD01 y
  have hint_opt (ρ : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)))
      [IsProbabilityMeasure ρ] : Integrable D_opt ρ :=
    Integrable.of_bound hD_opt_meas.aestronglyMeasurable 1 (ae_of_all ρ fun o ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hD_opt_01 o).1]; exact (hD_opt_01 o).2)
  have _ : IsProbabilityMeasure (M.map (Sum.inr (α := Unit))) :=
    isProbabilityMeasure_map' _ measurable_inr
  have h1 : Integrable D_opt (abortProb m₀ n q • Measure.dirac (Sum.inl ())) :=
    (hint_opt (Measure.dirac (Sum.inl ()))).smul_measure
      ((abortProb_le_one m₀ n q).trans_lt ENNReal.one_lt_top).ne
  have h2 : Integrable D_opt ((1 - abortProb m₀ n q) • M.map Sum.inr) :=
    (hint_opt (M.map Sum.inr)).smul_measure (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hD_opt_meas.stronglyMeasurable,
    integral_map measurable_inr.aemeasurable hD_opt_meas.aestronglyMeasurable,
    ENNReal.toReal_sub_of_le (abortProb_le_one m₀ n q) ENNReal.one_ne_top, ENNReal.toReal_one]
  simp [D_opt, smul_eq_mul]

/-- Distinguishing-advantage reduction for composite-modulus LWE normal form
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8): for any measurable
`[0, 1]`-valued distinguisher `D` against `lweSecretMixture` (`D_{ℤⁿ, q √(α² + s²)} mod q`)
vs uniform, running `D` on non-abort outputs (`0` on abort) preserves advantage up to
`(advNormal - 8 * ε) / 4`. -/
theorem distinguishing_advantage_compositeNormalForm {m₀ m' n q : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀)
    (secret : Fin n → ZMod q) (α s ε : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ s)
    (D : (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc 0 1) :
    let hσ : 0 < (q : ℝ) * √(α ^ 2 + s ^ 2) :=
      mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Real.sqrt_pos.mpr (by positivity))
    let μTarget := lweSecretMixture m' q
      (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α
    let μUnif' := Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q
    let D_opt : Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ :=
      Sum.elim (fun _ ↦ 0) D
    (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 8 * ε) / 4 ≤
      |∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)) -
        ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs))| := by
  intro hσ μTarget μUnif' D_opt
  set p := (abortProb m₀ n q).toReal
  have hp_le : p ≤ 3 / 4 := prob_extractInvertibleSubmatrix_default_fail_le_three_fourths hq hn hm₀
  have h1mp_ge : 1 / 4 ≤ 1 - p := by linarith
  have hD_opt_meas : Measurable D_opt := Measurable.sumElim measurable_const hD_meas
  have hD_opt_01 : ∀ o, D_opt o ∈ Set.Icc (0 : ℝ) 1 := fun o ↦ by
    cases o with | inl _ => simp [D_opt] | inr y => exact hD01 y
  let νIdeal : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
    abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
      (1 - abortProb m₀ n q) • μTarget.map Sum.inr
  let μLWE_red := (Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
    (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)
  let μUnif_red := (Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
    (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)
  have _ : IsProbabilityMeasure μTarget := isProbabilityMeasure_lweSecretMixture m' q _ α
  have hprob_LWE_red : IsProbabilityMeasure μLWE_red := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ
      (measurable_compositeNormalFormKernel s hs).aemeasurable]
    simp [fun x ↦
      (isProbabilityMeasure_compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs x).measure_univ]⟩
  have hprob_Id : IsProbabilityMeasure νIdeal := by
    have _ : IsProbabilityMeasure (μTarget.map (Sum.inr (α := Unit))) :=
      isProbabilityMeasure_map' _ measurable_inr
    refine ⟨?_⟩
    simp only [νIdeal, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [add_tsub_cancel_of_le (abortProb_le_one m₀ n q)]
  have htv_int : |∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂νIdeal| ≤ (1 - p) * (8 * ε) := by
    have h1 := abs_integral_sub_le_tvDist_div_two μLWE_red νIdeal hD_opt_meas hD_opt_01
    have h2 := tvDist_bind_compositeNormalFormKernel_lwe_le (m₀ := m₀) (m' := m')
      secret α s ε hα hs hε hε_le hη
    calc |∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂νIdeal|
        ≤ (1 - 0) * (tvDist μLWE_red νIdeal / 2) := h1
      _ ≤ (1 - p) * (8 * ε) := by linarith
  have hUnif_int : ∫ o, D_opt o ∂μUnif_red = (1 - p) * ∫ y, D y ∂μUnif' := by
    change ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
      (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs)) = _
    rw [bind_compositeNormalFormKernel_unif (m₀ := m₀) (m' := m') s hs]
    exact integral_abort_good_mixture D hD_meas hD01 μUnif'
  have hId_int : ∫ o, D_opt o ∂νIdeal = (1 - p) * ∫ y, D y ∂μTarget :=
    integral_abort_good_mixture D hD_meas hD01 μTarget
  have hrev : (1 - p) * |∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - (1 - p) * (8 * ε) ≤
      |∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂μUnif_red| := by
    have heq1 : |∫ o, D_opt o ∂νIdeal - ∫ o, D_opt o ∂μUnif_red| =
        (1 - p) * |∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| := by
      rw [hId_int, hUnif_int, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    have htri : |∫ o, D_opt o ∂νIdeal - ∫ o, D_opt o ∂μUnif_red| ≤
        |∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂νIdeal| +
          |∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂μUnif_red| := by
      have := abs_add_le (∫ o, D_opt o ∂νIdeal - ∫ o, D_opt o ∂μLWE_red)
        (∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂μUnif_red)
      rw [sub_add_sub_cancel] at this
      conv_rhs at this => rw [abs_sub_comm (∫ o, D_opt o ∂νIdeal)]
      exact this
    linarith
  by_cases hadv : 8 * ε ≤ |∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'|
  · have hmul : (1 / 4 : ℝ) * (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 8 * ε) ≤
        (1 - p) * (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 8 * ε) :=
      mul_le_mul_of_nonneg_right h1mp_ge (sub_nonneg.mpr hadv)
    linarith
  · exact (show (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 8 * ε) / 4 ≤ 0 by linarith).trans
      (abs_nonneg _)

/-- Self-parameter specialization (`s = α`) of `distinguishing_advantage_compositeNormalForm`. -/
theorem distinguishing_advantage_compositeNormalForm_self {m₀ m' n q : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀)
    (secret : Fin n → ZMod q) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter (gridLattice n q) ε ≤ α)
    (D : (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc 0 1) :
    let hσ : 0 < √2 * (q : ℝ) * α :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Nat.cast_pos.mpr (NeZero.pos q))) hα
    let μTarget := lweSecretMixture m' q
      (normalFormSecretPMF n q (√2 * (q : ℝ) * α) hσ) α
    let μUnif' := Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q
    let D_opt : Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ :=
      Sum.elim (fun _ ↦ 0) D
    (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 8 * ε) / 4 ≤
      |∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') α hα)) -
        ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
          (compositeNormalFormKernel (m₀ := m₀) (m' := m') α hα))| := by
  have h := distinguishing_advantage_compositeNormalForm (m₀ := m₀) (m' := m') hq hn hm₀
    secret α α ε hα hα hε hε_le hη D hD_meas hD01
  simpa only [normalFormSecretPMF_self_eq hα] using h

section Examples

private lemma blprsPrefixLen_2_30_le : blprsPrefixLen 2 30 ≤ 40 := by
  have hlog30 : Real.log 30 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (30 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
      _ < (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have hloglog : Real.log (Real.log 30) < 2 := by
    have hlog30_pos : 0 < Real.log (30 : ℝ) := Real.log_pos (by norm_num)
    rw [Real.log_lt_iff_lt_exp hlog30_pos]
    have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc Real.log (30 : ℝ) < 4 := hlog30
      _ < (5 / 2 : ℝ) ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hm2 : blprsPrefixM₂ 30 ≤ 8 := Nat.ceil_le.mpr (by norm_num; linarith)
  simp only [blprsPrefixLen, blprsPrefixM₁]
  omega

private example :
    IsUnit (Matrix.of ![![(2 : ZMod 30), 3], ![15, 14]]).det := by
  rw [Matrix.det_fin_two]
  norm_num
  rw [show (17 : ZMod 30) = ((17 : ℕ) : ZMod 30) by rfl, ZMod.isUnit_iff_coprime]
  decide

private example (A : Fin 40 → Fin 2 → ZMod 30) {idx : Fin 2 → Fin 40}
    (hsome : extractInvertibleSubmatrix 40 2 30 A = some idx) :
    StrictMono idx ∧ IsUnit (Matrix.of (fun i ↦ A (idx i))).det := by
  have hspec := isUnit_det_of_extractInvertibleSubmatrix A hsome
  exact ⟨hspec.1, hspec.2.2⟩

private example : blprsPrefixLen 2 30 ≤ 40 := blprsPrefixLen_2_30_le

private example (m' : ℕ) (secret : Fin 2 → ZMod 30) (α s : ℝ)
    (hα : 0 < α) (hs : 0 < s)
    (hη : Real.sqrt (Real.log (4 * 65) / Real.pi) / 30 ≤ s)
    (D : (Fin m' → (Fin 2 → ZMod 30) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc 0 1) :
    let hσ : 0 < (30 : ℝ) * √(α ^ 2 + s ^ 2) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    let μTarget := lweSecretMixture m' 30
      (normalFormSecretPMF 2 30 ((30 : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α
    let μUnif' := Measure.pi fun _ : Fin m' ↦ unifTorusMeasure 2 30
    let D_opt : Unit ⊕ (Fin m' → (Fin 2 → ZMod 30) × UnitAddCircle) → ℝ :=
      Sum.elim (fun _ ↦ 0) D
    (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 1 / 8) / 4 ≤
      |∫ o, D_opt o ∂((Measure.pi fun _ : Fin (40 + m') ↦ torusLWEMeasure 30 secret α).bind
          (compositeNormalFormKernel (m₀ := 40) (m' := m') s hs)) -
        ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (40 + m') ↦ unifTorusMeasure 2 30).bind
          (compositeNormalFormKernel (m₀ := 40) (m' := m') s hs))| := by
  have hsm := (smoothingParameter_gridLattice_le 2 30 (ε := 1 / 64) (by norm_num)).trans
    (by convert hη using 3; norm_num)
  simpa only [show (8 : ℝ) * (1 / 64) = 1 / 8 by norm_num, Nat.cast_ofNat] using
    distinguishing_advantage_compositeNormalForm (m₀ := 40) (m' := m') (n := 2) (q := 30)
      (by norm_num) (by norm_num) blprsPrefixLen_2_30_le secret α s (1 / 64) hα hs
      (by norm_num) (by norm_num) hsm D hD_meas hD01

end Examples

end CompositeNormalFormKernelAndTheorem

end Cslib.Crypto.LWE.CompositeNormalForm



