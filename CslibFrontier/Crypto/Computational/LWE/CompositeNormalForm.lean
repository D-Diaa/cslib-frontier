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
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Composite-Modulus LWE Normal Form (BLPRS13 Lemma 2.12)

Formalizes the normal-form transformation for composite-modulus continuous-error LWE
([BrakerskiLangloisPeikertRegevStehle2013], STOC 2013 / arXiv:1306.0281, Lemma 2.12 and
Claim 2.13, pp. 7–9).

Given `m₀ + m'` LWE (or uniform) samples `(a_i, b_i)` over `(ZMod q)ⁿ × UnitAddCircle` with
`q ≥ 25`, `n ≥ 1`, and `m₀ ≥ 16 n + ⌈4 ln ln q⌉`, the kernel extracts an invertible `n × n` block
`Abar` from the first `m₀` samples via `extractInvertibleSubmatrix` and, conditioned on success,
samples `w ← D_{q⁻¹ ℤⁿ, s, rep(bbar)}` to map each remaining sample `(a, b)` to
`(-(a ᵥ* Abar⁻¹), b + ⟨a', w mod q⟩ / q)`.

## Main definitions

* `Cslib.Crypto.LWE.CompositeNormalForm.blprsPrefixM₁`,
  `Cslib.Crypto.LWE.CompositeNormalForm.blprsPrefixM₂`,
  `Cslib.Crypto.LWE.CompositeNormalForm.blprsPrefixLen`: prefix lengths `16 * n`, `⌈4 ln ln q⌉`,
  and their sum.
* `Cslib.Crypto.LWE.CompositeNormalForm.normalFormSecretPMF`: discrete Gaussian `D_{ℤⁿ, σ} mod q`.
* `Cslib.Crypto.LWE.CompositeNormalForm.lweSecretMixture`: `m'`-sample torus-LWE mixture over a
  secret distribution `secretPMF`.
* `Cslib.Crypto.LWE.CompositeNormalForm.abortProb`: abort probability of
  `extractInvertibleSubmatrix` on uniform `(ZMod q)^(m₀ × n)`.
* `Cslib.Crypto.LWE.CompositeNormalForm.compositeNormalFormKernel`: measurable transformation
  kernel returning `Sum.inl ()` on abort and `Sum.inr` on transformed samples.

## Main results

* `Cslib.Crypto.LWE.CompositeNormalForm.prob_extractInvertibleSubmatrix_default_fail_le` and
  `prob_extractInvertibleSubmatrix_default_fail_le_three_fourths`:
  abort probability at most `2 * exp (-1) ≤ 3 / 4` for `m₀ ≥ blprsPrefixLen n q`.
* `Cslib.Crypto.LWE.CompositeNormalForm.measurable_compositeNormalFormKernel`: measurability of
  `compositeNormalFormKernel`.
* `Cslib.Crypto.LWE.CompositeNormalForm.bind_compositeNormalFormKernel_unif`: exact preservation of
  `Measure.pi (fun _ ↦ unifTorusMeasure n q)` conditioned on non-abort.
* `Cslib.Crypto.LWE.CompositeNormalForm.tvDist_bind_compositeNormalFormKernel_lwe_le` and
  `Cslib.Crypto.LWE.CompositeNormalForm.tvDist_bind_compositeNormalFormKernel_lwe_self_le`:
  `(1 - abortProb) * (16 * ε)` full-L¹ total variation closeness to `lweSecretMixture` with secret
  `D_{ℤⁿ, q √(α² + s²)} mod q` (or `D_{ℤⁿ, √2 q α} mod q` when `s = α`).
* `Cslib.Crypto.LWE.CompositeNormalForm.distinguishing_advantage_compositeNormalForm` and
  `Cslib.Crypto.LWE.CompositeNormalForm.distinguishing_advantage_compositeNormalForm_self`:
  advantage reduction `(|advNormal| - 8 * ε) / 4 ≤ |advReduced|`.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12 and Claim 2.13 (pp. 7–9).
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
@[expose] noncomputable def blprsPrefixM₂ (q : ℕ) : ℕ := Nat.ceil (4 * Real.log (Real.log q))

/-- Total prefix length `m₀ = 16 * n + ⌈4 ln ln q⌉` for composite normal form. -/
@[expose] noncomputable def blprsPrefixLen (n q : ℕ) : ℕ := blprsPrefixM₁ n + blprsPrefixM₂ q

/-- Default abort probability of `extractInvertibleSubmatrix` is at most `2 * exp (-1)`. -/
theorem prob_extractInvertibleSubmatrix_default_fail_le {q n m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤
      2 * Real.exp (-1) := by
  have hfail := prob_extractInvertibleSubmatrix_fail_le (n := n) hq (t₁ := 16) (t₂ := 4)
    (by norm_num) (by simp only [blprsPrefixM₁]; cast_linarith)
    (Nat.le_ceil (4 * Real.log (Real.log q))) hm₀
  have hexp1 : Real.exp (-(16 : ℝ) * n / 16) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by cast_linarith)
  have hexp2 : Real.exp (-(4 : ℝ) / 4) = Real.exp (-1) := by ring_nf
  linarith

/-- Default abort probability of `extractInvertibleSubmatrix` is at most `3 / 4` (so success
probability is at least `1 / 4`). -/
theorem prob_extractInvertibleSubmatrix_default_fail_le_three_fourths {q n m₀ : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toOuterMeasure
      {A | extractInvertibleSubmatrix m₀ n q A = none}).toReal ≤ (3 / 4 : ℝ) := by
  have hexp_neg1 : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
  linarith [prob_extractInvertibleSubmatrix_default_fail_le hq hn hm₀]

end PrefixBounds

section UnitCircleLiftAndAlgebra

private instance countable_gridLattice (n q : ℕ) : Countable (gridLattice n q) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private noncomputable def unitCircleRep (u : UnitAddCircle) : ℝ :=
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 u : Set.Ico (0 : ℝ) (0 + 1)).val

private lemma measurable_unitCircleRep : Measurable unitCircleRep := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact measurable_subtypeVal.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable

private lemma exists_int_unitCircleRep_coe (x : ℝ) :
    ∃ k : ℤ, unitCircleRep (x : UnitAddCircle) = x + k := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hcoe : ((unitCircleRep (x : UnitAddCircle) - x : ℝ) : UnitAddCircle) = 0 := by
    have h1 : (unitCircleRep (x : UnitAddCircle) : UnitAddCircle) = (x : UnitAddCircle) :=
      (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).symm_apply_apply (x : UnitAddCircle)
    rw [AddCircle.coe_sub, h1, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hcoe
  exact ⟨k, by rw [zsmul_eq_mul, mul_one] at hk; linarith⟩

private noncomputable def normalFormSample {n q : ℕ} (Abar : Matrix (Fin n) (Fin n) (ZMod q))
    (z : Fin n → ZMod q) (p : (Fin n → ZMod q) × UnitAddCircle) :
    (Fin n → ZMod q) × UnitAddCircle :=
  let a' : Fin n → ZMod q := -(p.1 ᵥ* Abar⁻¹)
  (a', p.2 + (↑(((∑ i : Fin n, (a' i).val * (z i).val : ℕ) : ℝ) / (q : ℝ)) : UnitAddCircle))

private lemma measurable_normalFormSample {n q : ℕ} [NeZero q]
    (Abar : Matrix (Fin n) (Fin n) (ZMod q)) (z : Fin n → ZMod q) :
    Measurable (normalFormSample Abar z) :=
  ((measurable_of_countable (f := fun a : Fin n → ZMod q ↦ -(a ᵥ* Abar⁻¹))).comp
    measurable_fst).prodMk <| measurable_snd.add <| (measurable_of_countable (f := fun a ↦
    (↑(((∑ i : Fin n, (-(a ᵥ* Abar⁻¹) i).val * (z i).val : ℕ) : ℝ) / (q : ℝ)) :
      UnitAddCircle))).comp measurable_fst

private lemma coe_div_zmod_eq {q : ℕ} [NeZero q] (m : ℕ) :
    (↑((m : ℝ) / (q : ℝ)) : UnitAddCircle) = ↑(((m : ZMod q).val : ℝ) / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hsplit : (m : ℝ) / q = ((m : ZMod q).val : ℝ) / q + (((m / q : ℕ) : ℤ) : ℝ) := by
    rw [ZMod.val_natCast, show (m : ℝ) = ((m % q : ℕ) : ℝ) + (q : ℝ) * ((m / q : ℕ) : ℝ) by
      exact_mod_cast (by rw [add_comm]; exact (Nat.div_add_mod m q).symm),
      add_div, mul_div_cancel_left₀ _ hq0, Int.cast_natCast]
  have hz : ((((m / q : ℕ) : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨(m / q : ℕ), by simp⟩
  rw [hsplit, AddCircle.coe_add, hz, add_zero]

private lemma coe_div_dotProduct_eq {n q : ℕ} [NeZero q] (u v : Fin n → ZMod q) :
    (↑(((∑ i : Fin n, (u i).val * (v i).val : ℕ) : ℝ) / (q : ℝ)) : UnitAddCircle) =
      ↑(((dotProduct u v).val : ℝ) / (q : ℝ)) := by
  rw [coe_div_zmod_eq]
  congr 3
  simp [dotProduct]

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
  have hcancel : a ⬝ᵥ secret + a' ⬝ᵥ (z' + Abar *ᵥ secret) = a' ⬝ᵥ z' := by
    have h1 : a' ⬝ᵥ (Abar *ᵥ secret) = -(a ⬝ᵥ secret) := by
      rw [Matrix.dotProduct_mulVec, show a' = -(a ᵥ* Abar⁻¹) from rfl, Matrix.neg_vecMul,
        Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hAbar, Matrix.vecMul_one, neg_dotProduct]
    rw [dotProduct_add, h1]
    ring
  dsimp only
  have hsum_eq : ((((∑ i, (a i).val * (secret i).val) +
      ∑ i, (a' i).val * ((z' + Abar *ᵥ secret) i).val : ℕ) : ZMod q)) = a' ⬝ᵥ z' := by
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hcancel
  rw [add_assoc, add_comm e _, ← add_assoc, ← AddCircle.coe_add, ← add_div, ← Nat.cast_add,
    coe_div_zmod_eq, hsum_eq, ← coe_div_dotProduct_eq a' z']
  rfl

private noncomputable def negVecMulEquiv {n q : ℕ} {Abar : Matrix (Fin n) (Fin n) (ZMod q)}
    (hAbar : IsUnit Abar.det) : (Fin n → ZMod q) ≃ (Fin n → ZMod q) where
  toFun a := -(a ᵥ* Abar⁻¹)
  invFun a' := -(a' ᵥ* Abar)
  left_inv a := by
    simp [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hAbar]
  right_inv a' := by
    simp [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hAbar]

private lemma map_normalFormSample_unif {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det) (z : Fin n → ZMod q) :
    (unifTorusMeasure n q).map (normalFormSample Abar z) = unifTorusMeasure n q := by
  let e := negVecMulEquiv hAbar
  have hmeas := measurable_normalFormSample Abar z
  ext S hS
  rw [Measure.map_apply hmeas hS, unifTorusMeasure, Measure.prod_apply (hmeas hS),
    Measure.prod_apply hS, lintegral_fintype, lintegral_fintype]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Cslib.Probability.PMF.uniformOfFintype_apply]
  refine Fintype.sum_equiv e _ _ fun a ↦ congrArg (· * _) ?_
  set c : UnitAddCircle := ↑(((∑ i : Fin n, (e a i).val * (z i).val : ℕ) : ℝ) / q)
  have hset : Prod.mk a ⁻¹' (normalFormSample Abar z ⁻¹' S) =
      (· + c) ⁻¹' (Prod.mk (e a) ⁻¹' S) := by
    ext b; simp [normalFormSample, e, negVecMulEquiv, c]
  rw [hset]
  exact (measurePreserving_add_right (volume : Measure UnitAddCircle) c).measure_preimage
    (hS.preimage measurable_prodMk_left).nullMeasurableSet

private lemma map_normalFormSample_torusLWEMeasure {n q : ℕ} [NeZero q]
    {Abar : Matrix (Fin n) (Fin n) (ZMod q)} (hAbar : IsUnit Abar.det)
    (secret z' : Fin n → ZMod q) (α : ℝ) :
    (torusLWEMeasure q secret α).map (normalFormSample Abar (z' + Abar *ᵥ secret)) =
      torusLWEMeasure q z' α := by
  let e := negVecMulEquiv hAbar
  let φ (s : Fin n → ZMod q) (p : (Fin n → ZMod q) × UnitAddCircle) :=
    (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (s i).val : ℕ) : ℝ) / q) + p.2)
  have hmeas_φ (s : Fin n → ZMod q) : Measurable (φ s) :=
    measurable_fst.prodMk <| ((measurable_of_countable (f := fun a : Fin n → ZMod q ↦
      (↑(((∑ i : Fin n, (a i).val * (s i).val : ℕ) : ℝ) / q) : UnitAddCircle))).comp
        measurable_fst).add measurable_snd
  have hunif : (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.map e =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _),
      Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  dsimp only [torusLWEMeasure]
  rw [Measure.map_map (measurable_normalFormSample _ _) (hmeas_φ secret),
    show normalFormSample Abar (z' + Abar *ᵥ secret) ∘ φ secret = φ z' ∘ Prod.map e id from
      funext fun ⟨a, u⟩ ↦ normalFormSample_lwe_cancel hAbar a secret z' u,
    ← Measure.map_map (hmeas_φ z') ((measurable_of_countable _).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id, Measure.map_id, hunif]

private lemma map_pi_normalFormSample {m' n q : ℕ} [NeZero q]
    (Abar : Matrix (Fin n) (Fin n) (ZMod q)) (z : Fin n → ZMod q)
    (μ : Measure ((Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin m' ↦ μ).map (fun s₁ ↦ Sum.inr (α := Unit) fun j ↦
        normalFormSample Abar z (s₁ j)) =
      (Measure.pi fun _ : Fin m' ↦ μ.map (normalFormSample Abar z)).map Sum.inr := by
  have hm : Measurable (fun (s₁ : Fin m' → _) (j : Fin m') ↦ normalFormSample Abar z (s₁ j)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_normalFormSample Abar z).comp (measurable_pi_apply j)
  change Measure.map (Sum.inr ∘ fun (s₁ : Fin m' → _) (j : Fin m') ↦
    normalFormSample Abar z (s₁ j)) _ = _
  rw [← Measure.map_map measurable_inr hm,
    Measure.pi_map_pi fun _ ↦ (measurable_normalFormSample Abar z).aemeasurable]

end UnitCircleLiftAndAlgebra

section ProductAndTotalVariationTools

private lemma tvDist_bind_left_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ : α → Measure β) (hκ : Measurable κ) [∀ x, IsProbabilityMeasure (κ x)] :
    tvDist (μ₁.bind κ) (μ₂.bind κ) ≤ tvDist μ₁ μ₂ := by
  have hprob (μ : Measure α) [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]; simp⟩
  obtain ⟨t, ht⟩ := exists_isHahnDecomposition (μ₁.bind κ) (μ₂.bind κ)
  have hsub (s : Set β) (hs : MeasurableSet s) :
      |(μ₁.bind κ).real s - (μ₂.bind κ).real s| ≤ tvDist μ₁ μ₂ / 2 := by
    have hr (μ : Measure α) : (μ.bind κ).real s = ∫ x, (κ x).real s ∂μ := by
      rw [Measure.real, Measure.bind_apply hs hκ.aemeasurable]
      exact (integral_toReal ((Measure.measurable_coe hs).comp hκ).aemeasurable
        (ae_of_all μ fun x ↦ measure_lt_top (κ x) s)).symm
    rw [hr μ₁, hr μ₂]
    simpa only [one_mul, sub_zero, Function.comp_def, Measure.real_def] using
      abs_integral_sub_le_tvDist_div_two μ₁ μ₂
        ((Measure.measurable_coe hs).comp hκ).ennreal_toReal
        fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [ht.tvDist_eq]
  have h1 := (abs_le.mp (hsub t ht.measurableSet)).1
  have h2 := (abs_le.mp (hsub tᶜ ht.measurableSet.compl)).2
  linarith

private lemma measurable_uncurry_of_countable {γ β δ : Type*}
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    [MeasurableSpace β] [MeasurableSpace δ]
    (f : γ → β → δ) (hf : ∀ c, Measurable (f c)) :
    Measurable (Function.uncurry f) := fun S hS ↦ by
  rw [show Function.uncurry f ⁻¹' S = ⋃ c : γ, ({c} : Set γ) ×ˢ (f c ⁻¹' S) by ext ⟨_, _⟩; simp]
  exact MeasurableSet.iUnion fun c ↦ (measurableSet_singleton c).prod (hf c hS)

private lemma measure_map_countable_apply {γ δ : Type*}
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ] [MeasurableSpace δ]
    (ν : Measure γ) {g : γ → δ} (hg : Measurable g) {S : Set δ} (hS : MeasurableSet S) :
    (ν.map g) S = ∑' c : γ, ν {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g c) := by
  classical
  rw [Measure.map_apply hg hS, ← lintegral_indicator_one (hg hS),
    lintegral_countable' (f := (g ⁻¹' S).indicator 1)]
  exact tsum_congr fun c ↦ by simp [Set.indicator_apply, mul_comm]

private lemma bind_prod_map_kernel {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [Countable γ] [MeasurableSingletonClass γ]
    (ν : Measure α) (μ : Measure β) [IsProbabilityMeasure μ]
    (κ : α → Measure γ) (hκ : Measurable κ)
    (f : γ → β → δ) (hf : ∀ c, Measurable (f c)) :
    (ν.prod μ).bind (fun p ↦ (κ p.1).map fun c ↦ f c p.2) =
      (ν.bind κ).bind fun c ↦ μ.map fun b ↦ f c b := by
  classical
  have hLHS (S : Set δ) (hS : MeasurableSet S) (p : α × β) :=
    measure_map_countable_apply (κ p.1) (g := fun c ↦ f c p.2) (measurable_of_countable _) hS
  have hm_c (c : γ) : Measurable (fun a : α ↦ (κ a) {c}) :=
    (Measure.measurable_coe (measurableSet_singleton c)).comp hκ
  have hm_term (S : Set δ) (hS : MeasurableSet S) (c : γ) :
      Measurable (fun p : α × β ↦
        (κ p.1) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c p.2)) :=
    ((hm_c c).comp measurable_fst).mul ((measurable_one.indicator (hf c hS)).comp measurable_snd)
  have hmap_meas : Measurable (fun p : α × β ↦ (κ p.1).map fun c ↦ f c p.2) :=
    Measure.measurable_of_measurable_coe _ fun S hS ↦ by
      simp_rw [hLHS S hS]
      exact Measurable.tsum (hm_term S hS)
  ext S hS
  rw [Measure.bind_apply hS hmap_meas.aemeasurable,
    Measure.bind_apply hS (measurable_of_countable _).aemeasurable]
  simp_rw [hLHS S hS]
  rw [lintegral_prod _ (Measurable.tsum (hm_term S hS)).aemeasurable]
  have hinner (a : α) :
      ∫⁻ b, ∑' c : γ, (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b) ∂μ =
        ∑' c : γ, (κ a) {c} * (μ.map fun b ↦ f c b) S := by
    rw [lintegral_tsum (f := fun c b ↦ (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b))
      fun c ↦ (measurable_const.mul (measurable_one.indicator (hf c hS))).aemeasurable]
    exact tsum_congr fun c ↦ by
      rw [show (fun b ↦ (κ a) {c} * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (f c b)) =
            fun b ↦ (κ a) {c} * (f c ⁻¹' S).indicator 1 b from rfl,
        lintegral_const_mul _ (measurable_one.indicator (hf c hS)),
        lintegral_indicator_one (hf c hS), Measure.map_apply (hf c) hS]
  simp_rw [hinner]
  rw [lintegral_tsum fun c ↦ ((hm_c c).mul_const _).aemeasurable,
    lintegral_countable' (f := fun c ↦ (μ.map fun b ↦ f c b) S)]
  exact tsum_congr fun c ↦ by
    rw [lintegral_mul_const _ (hm_c c), ← Measure.bind_apply (measurableSet_singleton c)
      hκ.aemeasurable, mul_comm]

private lemma measurable_append {m₀ m' : ℕ} {X : Type*} [MeasurableSpace X] :
    Measurable (fun p : (Fin m₀ → X) × (Fin m' → X) ↦ Fin.append p.1 p.2) :=
  measurable_pi_iff.mpr <| Fin.addCases
    (fun i ↦ by simpa [Fin.append_left, Function.comp_def] using
      (measurable_pi_apply i).comp measurable_fst)
    (fun j ↦ by simpa [Fin.append_right, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd)

private lemma map_split_pi {m₀ m' : ℕ} {X : Type*} [MeasurableSpace X]
    (μ₀ : Measure X) [IsProbabilityMeasure μ₀] :
    Measure.pi (fun _ : Fin (m₀ + m') ↦ μ₀) =
      ((Measure.pi fun _ : Fin m₀ ↦ μ₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀)).map
        (fun p ↦ Fin.append p.1 p.2) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply measurable_append (MeasurableSet.univ_pi hs),
    show (fun p : (Fin m₀ → X) × (Fin m' → X) ↦ Fin.append p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i ↦ s (Fin.castAdd m' i)) ×ˢ (Set.univ.pi fun j ↦ s (Fin.natAdd m₀ j)) by
      ext ⟨u, v⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun i ↦ by simpa using h (Fin.castAdd m' i),
        fun j ↦ by simpa using h (Fin.natAdd m₀ j)⟩, fun ⟨hu, hv⟩ ↦ Fin.addCases
        (fun i ↦ by simpa using hu i) (fun j ↦ by simpa using hv j)⟩,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private lemma map_proj_injective_pi {m₀ n : ℕ} {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν]
    {idx : Fin n → Fin m₀} (hidx : Function.Injective idx) :
    (Measure.pi fun _ : Fin m₀ ↦ ν).map (fun f : Fin m₀ → β ↦ fun i : Fin n ↦ f (idx i)) =
      Measure.pi fun _ : Fin n ↦ ν := by
  classical
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i))
    (MeasurableSet.univ_pi hs)]
  let t : Fin m₀ → Set β := Function.extend idx s fun _ ↦ Set.univ
  have hpre : (fun f : Fin m₀ → β ↦ fun i : Fin n ↦ f (idx i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    refine ⟨fun hf k ↦ ?_, fun hf i ↦ by simpa [hidx.extend_apply] using hf (idx i)⟩
    by_cases hk : ∃ i, idx i = k
    · obtain ⟨i, rfl⟩ := hk
      simpa [hidx.extend_apply] using hf i
    · simp [Function.extend_apply' _ _ _ hk]
  rw [hpre, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image idx)) fun k _ hk ↦ ?_,
    Finset.prod_image fun _ _ _ _ h ↦ hidx h]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [t, hidx.extend_apply]
  · have hnot : ¬ ∃ i, idx i = k := fun ⟨i, hi⟩ ↦
      hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [t, Function.extend_apply' _ _ _ hnot]

private lemma pi_uniformOfFintype_eq {m₀ n q : ℕ} [NeZero q] :
    (Measure.pi fun _ : Fin m₀ ↦
        (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure := by
  refine Measure.ext_of_singleton fun A₀ ↦ ?_
  rw [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton A₀),
    Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Cslib.Probability.PMF.uniformOfFintype_apply]
  simp [Fintype.card_pi, ← ENNReal.inv_pow]

private lemma bind_uniform_prod_eq_sum {α β Y : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace Y]
    (R : Measure β) [IsProbabilityMeasure R]
    (K : α × β → Measure Y) (hK : Measurable K) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure.prod R).bind K =
      ∑ a : α, ((Fintype.card α : ℝ≥0)⁻¹) • (R.bind fun b ↦ K (a, b)) := by
  ext S hS
  rw [Measure.bind_apply hS hK.aemeasurable,
    lintegral_prod (f := fun z ↦ K z S) ((Measure.measurable_coe hS).comp hK).aemeasurable,
    lintegral_fintype]
  simp only [sum_apply, smul_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Cslib.Probability.PMF.uniformOfFintype_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.bind_apply hS (f := fun b ↦ K (a, b))
      (hK.comp (measurable_const.prodMk measurable_id)).aemeasurable,
    mul_comm, ← ENNReal.coe_natCast (Fintype.card α),
    ← ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card α : ℝ≥0) ≠ 0)]
  rfl

end ProductAndTotalVariationTools

section GaussianEquivalenceAndScaling

private lemma continuousGaussianMeasure_eq_map_toLp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    continuousGaussianMeasure (E := EuclideanSpace ℝ (Fin n)) α =
      Measure.map (WithLp.toLp 2)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)) := by
  have htoLp : Measurable (WithLp.toLp (2 : ℝ≥0∞) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hmul : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ (α / √(2 * Real.pi)) * x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  rw [continuousGaussianMeasure, gaussianWeight_withDensity_eq_map_stdGaussian α hα,
    ← (measurePreserving_toLp_pi_gaussianReal (Fin n)).map_eq,
    Measure.map_map (continuous_const_smul _).measurable htoLp,
    show ((α / √(2 * Real.pi)) • ·) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ fun (x : Fin n → ℝ) i ↦ (α / √(2 * Real.pi)) * x i from
      funext fun _ ↦ by ext; simp,
    ← Measure.map_map htoLp hmul,
    Measure.pi_map_pi (f := fun _ (t : ℝ) ↦ (α / √(2 * Real.pi)) * t)
      fun _ ↦ (measurable_const.mul measurable_id).aemeasurable]
  congr 2
  funext _
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [div_pow, mul_pow, Real.pi_nonneg,
    max_eq_left (by positivity : (0 : ℝ) ≤ α ^ 2 / (2 * Real.pi))]

open scoped Pointwise in
private noncomputable def gridLatticeToIntEquiv (n q : ℕ) [NeZero q] :
    ↥(gridLattice n q) ≃ ↥(intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) where
  toFun w := ⟨(q : ℝ) • w.val, by
    have hw := (SetLike.ext_iff.mp (gridLattice_eq_smul_intLattice (n := n) q) w.val).mp w.property
    obtain ⟨y, hy, hyw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have heq : (q : ℝ) • w.val = y := by rw [← hyw, smul_smul, mul_inv_cancel₀ hq0, one_smul]
    rwa [heq]⟩
  invFun y := ⟨(q : ℝ)⁻¹ • y.val, by
    rw [gridLattice_eq_smul_intLattice (n := n) q]
    exact Submodule.smul_mem_pointwise_smul _ _ _ y.property⟩
  left_inv w := Subtype.ext <| by simp [smul_smul, (by exact_mod_cast NeZero.ne q : (q : ℝ) ≠ 0)]
  right_inv y := Subtype.ext <| by simp [smul_smul, (by exact_mod_cast NeZero.ne q : (q : ℝ) ≠ 0)]

/-- Discrete Gaussian over `ℤⁿ` reduced modulo `q`: `D_{ℤⁿ, σ} mod q`. -/
@[expose] noncomputable def normalFormSecretPMF (n q : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    PMF (Fin n → ZMod q) :=
  (ZLattice.discreteGaussian (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) σ hσ 0).map
    fun y j ↦ (gridCoord 1 y.val j : ZMod q)

private lemma map_gridMod_discreteGaussian_gridLattice {n q : ℕ} [NeZero q]
    (β : ℝ) (hβ : 0 < β) :
    (ZLattice.discreteGaussian (gridLattice n q) β hβ 0).map (fun w ↦ gridMod q w.val) =
      normalFormSecretPMF n q ((q : ℝ) * β)
        (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) hβ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let e := gridLatticeToIntEquiv n q
  have hwt (w : ↥(gridLattice n q)) :
      gaussianWeight β (w.val - 0) = gaussianWeight ((q : ℝ) * β) ((e w).val - 0) := by
    simp only [sub_zero, gaussianWeight, show ‖(e w).val‖ = (q : ℝ) * ‖w.val‖ by
      rw [show (e w).val = (q : ℝ) • w.val from rfl, norm_smul, Real.norm_of_nonneg hq_pos.le]]
    congr 1
    field_simp [hq_pos.ne']
  have hgauss : (ZLattice.discreteGaussian (gridLattice n q) β hβ 0).map e =
      ZLattice.discreteGaussian (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((q : ℝ) * β)
        (mul_pos hq_pos hβ) 0 := by
    ext y
    rw [PMF.map_apply, tsum_eq_single (e.symm y) fun w hw ↦ by
      simp [show y ≠ e w from fun h ↦ hw (e.symm_apply_eq.mpr h).symm]]
    simp only [e.apply_symm_apply, ↓reduceIte, ZLattice.discreteGaussian_apply, hwt,
      ZLattice.gaussianMass]
    congr 2
    exact e.tsum_eq fun y' ↦ gaussianWeight ((q : ℝ) * β) (y'.val - 0)
  rw [show (fun w : ↥(gridLattice n q) ↦ gridMod q w.val) =
      (fun y : ↥(intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ↦
        fun j ↦ (gridCoord 1 y.val j : ZMod q)) ∘ e from
      funext fun w ↦ funext fun j ↦ by simp [gridMod, gridCoord, e, gridLatticeToIntEquiv],
    ← PMF.map_comp, hgauss]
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
@[expose] noncomputable def lweSecretMixture (m' q : ℕ) [NeZero q] {n : ℕ}
    (secretPMF : PMF (Fin n → ZMod q)) (α : ℝ) :
    Measure (Fin m' → (Fin n → ZMod q) × UnitAddCircle) :=
  secretPMF.toMeasure.bind fun z ↦ Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q z α

/-- Abort probability of `extractInvertibleSubmatrix` on uniform `(ZMod q)^(m₀ × n)`. -/
@[expose] noncomputable def abortProb (m₀ n q : ℕ) [NeZero q] : ℝ≥0∞ :=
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

private lemma compositeNormalFormKernel_append_none {m₀ m' n q : ℕ} (s : ℝ) (hs : 0 < s)
    {A₀ : Fin m₀ → Fin n → ZMod q} (hnone : extractInvertibleSubmatrix m₀ n q A₀ = none)
    (b₀ : Fin m₀ → UnitAddCircle) (rest : Fin m' → (Fin n → ZMod q) × UnitAddCircle) :
    compositeNormalFormKernel s hs (Fin.append (fun i ↦ (A₀ i, b₀ i)) rest) =
      Measure.dirac (Sum.inl ()) := by
  simp [compositeNormalFormKernel, hnone]

private noncomputable def kernelBranch {m₀ m' n q : ℕ} (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q)
    (samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) :
    Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :=
  match extractInvertibleSubmatrix m₀ n q A₀ with
  | none => Measure.dirac (Sum.inl ())
  | some idx =>
    (ZLattice.discreteGaussian (gridLattice n q) s hs
      (WithLp.toLp 2 fun i ↦ unitCircleRep (samples (Fin.castAdd m' (idx i))).2)).toMeasure.map
      fun w ↦ Sum.inr fun j ↦
        normalFormSample (Matrix.of fun i ↦ A₀ (idx i)) (gridMod q w.val)
          (samples (Fin.natAdd m₀ j))

private lemma isProbabilityMeasure_compositeNormalFormKernel {m₀ m' n q : ℕ}
    (s : ℝ) (hs : 0 < s) (samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) :
    IsProbabilityMeasure (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs samples) := by
  dsimp only [compositeNormalFormKernel]
  cases extractInvertibleSubmatrix m₀ n q (fun i ↦ (samples (Fin.castAdd m' i)).1) <;>
    infer_instance

private lemma measurable_kernelBranch {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q)
    (S : Set (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle))) (hS : MeasurableSet S) :
    Measurable fun samples ↦ kernelBranch (m₀ := m₀) (m' := m') s hs A₀ samples S := by
  dsimp only [kernelBranch]
  cases extractInvertibleSubmatrix m₀ n q A₀ with
  | none => exact measurable_const
  | some idx =>
      let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
      let c := fun samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle ↦
        WithLp.toLp 2 fun i ↦ unitCircleRep (samples (Fin.castAdd m' (idx i))).2
      have hc : Measurable c := (PiLp.continuous_toLp 2 _).measurable.comp <|
        measurable_pi_iff.mpr fun _ ↦
          measurable_unitCircleRep.comp (measurable_snd.comp (measurable_pi_apply _))
      have hsum : (fun samples ↦ ((ZLattice.discreteGaussian (gridLattice n q) s hs
          (c samples)).toMeasure.map fun w ↦ Sum.inr (α := Unit) fun j : Fin m' ↦
            normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) S) =
          fun samples ↦ ∑' w : gridLattice n q,
            (ZLattice.discreteGaussian (gridLattice n q) s hs (c samples)) w *
              S.indicator 1 (Sum.inr fun j ↦
                normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j))) :=
        funext fun samples ↦ by
          simpa [Pi.one_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using
            measure_map_countable_apply (ZLattice.discreteGaussian _ s hs (c samples)).toMeasure
              (measurable_of_countable _) hS
      change Measurable fun samples ↦ _
      rw [hsum]
      refine Measurable.tsum fun w ↦ ?_
      have hm1 : Measurable fun samples ↦
          (ZLattice.discreteGaussian (gridLattice n q) s hs (c samples)) w := by
        simpa [Function.comp_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)]
          using (Measure.measurable_coe (measurableSet_singleton w)).comp
            ((measurable_discreteGaussian_toMeasure _ s hs).comp hc)
      have hf_w : Measurable fun samples : Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle ↦
          Sum.inr (α := Unit) fun j : Fin m' ↦
            normalFormSample Abar (gridMod q w.val) (samples (Fin.natAdd m₀ j)) :=
        measurable_inr.comp <| measurable_pi_iff.mpr fun _ ↦
          (measurable_normalFormSample _ _).comp (measurable_pi_apply _)
      exact hm1.mul (measurable_one.indicator (hf_w hS))

/-- Measurability of `compositeNormalFormKernel`. -/
theorem measurable_compositeNormalFormKernel {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s) :
    Measurable (compositeNormalFormKernel (m₀ := m₀) (m' := m') (n := n) (q := q) s hs) := by
  let prefixA : (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) → Fin m₀ → Fin n → ZMod q :=
    fun samples i ↦ (samples (Fin.castAdd m' i)).1
  have hprefixA : Measurable prefixA :=
    measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_pi_apply _)
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  have hsum (samples) : compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs samples S =
      ∑ A₀, if prefixA samples = A₀ then kernelBranch s hs A₀ samples S else 0 := by
    rw [Finset.sum_ite_eq]
    simp [compositeNormalFormKernel, kernelBranch, prefixA]
  simp_rw [hsum]
  exact Finset.measurable_sum _ fun A₀ _ ↦
    Measurable.ite (hprefixA (measurableSet_singleton A₀))
      (measurable_kernelBranch s hs A₀ S hS) measurable_const

private lemma isProbabilityMeasure_lweSecretMixture (m' q : ℕ) [NeZero q] {n : ℕ}
    (secretPMF : PMF (Fin n → ZMod q)) (α : ℝ) :
    IsProbabilityMeasure (lweSecretMixture m' q secretPMF α) :=
  ⟨by rw [lweSecretMixture, Measure.bind_apply MeasurableSet.univ
        (measurable_of_countable _).aemeasurable]; simp⟩

private lemma bind_pi_prefix_suffix_sum {m₀ m' n q : ℕ} [NeZero q] {β Y : Type*}
    [MeasurableSpace β] [MeasurableSpace Y]
    (ν₀ : Measure β) [IsProbabilityMeasure ν₀]
    (ψ : (Fin n → ZMod q) → β → UnitAddCircle) (hψ : ∀ a, Measurable (ψ a))
    (K : (Fin (m₀ + m') → (Fin n → ZMod q) × UnitAddCircle) → Measure Y) (hK : Measurable K) :
    let μ₀ := ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod ν₀).map
      fun p ↦ (p.1, ψ p.1 p.2)
    (Measure.pi fun _ : Fin (m₀ + m') ↦ μ₀).bind K =
      ∑ A₀ : Fin m₀ → Fin n → ZMod q,
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) •
          (((Measure.pi fun _ : Fin m₀ ↦ ν₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀)).bind
            fun p ↦ K (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2)) := by
  intro μ₀
  have hφ : Measurable (fun p : (Fin n → ZMod q) × β ↦ (p.1, ψ p.1 p.2)) :=
    measurable_fst.prodMk (measurable_uncurry_of_countable ψ hψ)
  let eAP := (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ZMod q) β (Fin m₀)).symm
  have hpre_pi : Measure.pi (fun _ : Fin m₀ ↦ μ₀) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure.prod
        (Measure.pi fun _ : Fin m₀ ↦ ν₀)).map fun p i ↦ (p.1 i, ψ (p.1 i) (p.2 i)) := by
    rw [← Measure.pi_map_pi fun _ ↦ hφ.aemeasurable,
      (measurePreserving_arrowProdEquivProdArrow (Fin n → ZMod q) β (Fin m₀)
        (fun _ ↦ _) (fun _ ↦ ν₀)).symm.map_eq.symm,
      pi_uniformOfFintype_eq]
    rw [Measure.map_map (g := fun x i ↦ ((x i).1, ψ (x i).1 (x i).2)) (f := ⇑eAP)
      (measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)) eAP.measurable]
    rfl
  have hm_pre : Measurable fun p : (Fin m₀ → Fin n → ZMod q) × (Fin m₀ → β) ↦
      fun i ↦ (p.1 i, ψ (p.1 i) (p.2 i)) :=
    (measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)).comp eAP.measurable
  have hm_tot : Measurable fun q : (Fin m₀ → Fin n → ZMod q) ×
      ((Fin m₀ → β) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) ↦
      Fin.append (fun i ↦ (q.1 i, ψ (q.1 i) (q.2.1 i))) q.2.2 :=
    measurable_append.comp ((hm_pre.prodMap measurable_id).comp
      MeasurableEquiv.prodAssoc.symm.measurable)
  have hcomp : Measure.pi (fun _ : Fin (m₀ + m') ↦ μ₀) =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure.prod
        ((Measure.pi fun _ : Fin m₀ ↦ ν₀).prod (Measure.pi fun _ : Fin m' ↦ μ₀))).map
        fun q ↦ Fin.append (fun i ↦ (q.1 i, ψ (q.1 i) (q.2.1 i))) q.2.2 := by
    let μA := (Cslib.Probability.PMF.uniformOfFintype (Fin m₀ → Fin n → ZMod q)).toMeasure
    have hpm : Measure.map (Prod.map (fun (p : (Fin m₀ → Fin n → ZMod q) × (Fin m₀ → β)) i ↦
          (p.1 i, ψ (p.1 i) (p.2 i))) id)
        ((μA.prod (Measure.pi fun _ : Fin m₀ ↦ ν₀)).prod (Measure.pi fun _ : Fin m' ↦ μ₀)) =
        ((μA.prod (Measure.pi fun _ : Fin m₀ ↦ ν₀)).map fun p i ↦ (p.1 i, ψ (p.1 i) (p.2 i))).prod
          (Measure.pi fun _ : Fin m' ↦ μ₀) := by
      rw [← Measure.map_prod_map _ _ hm_pre measurable_id, Measure.map_id]
    rw [map_split_pi μ₀, hpre_pi, ← hpm,
      Measure.map_map measurable_append (hm_pre.prodMap measurable_id),
      ← (measurePreserving_prodAssoc μA (Measure.pi fun _ : Fin m₀ ↦ ν₀)
        (Measure.pi fun _ : Fin m' ↦ μ₀)).symm.map_eq,
      Measure.map_map (measurable_append.comp (hm_pre.prodMap measurable_id))
        MeasurableEquiv.prodAssoc.symm.measurable]
    rfl
  rw [hcomp, Measure.bind_map hm_tot.aemeasurable hK.aemeasurable]
  exact bind_uniform_prod_eq_sum _ _ (hK.comp hm_tot)

private lemma abortProb_le_one (m₀ n q : ℕ) [NeZero q] : abortProb m₀ n q ≤ 1 :=
  (OuterMeasure.mono _ (Set.subset_univ _)).trans_eq <| by
    change (Cslib.Probability.PMF.uniformOfFintype _).toOuterMeasure Set.univ = 1
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]

private lemma abortProb_eq_card_mul (m₀ n q : ℕ) [NeZero q] :
    abortProb m₀ n q =
      ((Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
        extractInvertibleSubmatrix m₀ n q A₀ = none).card : ℝ≥0∞) *
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹ : ℝ≥0∞) := by
  dsimp only [abortProb]
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← Finset.sum_filter]
  simp [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul]

private lemma sum_abort_and_good {m₀ n q : ℕ} [NeZero q] {α : Type*} [MeasurableSpace α]
    (μ : (Fin m₀ → Fin n → ZMod q) → Measure (Unit ⊕ α)) (μGood : Measure (Unit ⊕ α))
    (hNone : ∀ A₀, extractInvertibleSubmatrix m₀ n q A₀ = none → μ A₀ = Measure.dirac (Sum.inl ()))
    (hGood : ∀ A₀, ∀ idx, extractInvertibleSubmatrix m₀ n q A₀ = some idx → μ A₀ = μGood) :
    (∑ A₀ : Fin m₀ → Fin n → ZMod q,
        ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹) • μ A₀) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) + (1 - abortProb m₀ n q) • μGood := by
  classical
  let w : ℝ≥0 := (Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0)⁻¹
  have hw : (w : ℝ≥0∞) = ((Fintype.card (Fin m₀ → Fin n → ZMod q) : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.coe_inv (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card _ : ℝ≥0) ≠ 0),
      ENNReal.coe_natCast]
  set bad := Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
    extractInvertibleSubmatrix m₀ n q A₀ = none
  set good := Finset.univ.filter fun A₀ : Fin m₀ → Fin n → ZMod q ↦
    extractInvertibleSubmatrix m₀ n q A₀ ≠ none
  have h1 : ∑ A₀ ∈ bad, w • μ A₀ = abortProb m₀ n q • Measure.dirac (Sum.inl ()) := by
    rw [Finset.sum_congr rfl fun A₀ h ↦ congrArg (w • ·) (hNone A₀ (Finset.mem_filter.mp h).2),
      Finset.sum_const, ← smul_assoc, nsmul_eq_mul]
    ext S hS
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    push_cast
    rw [abortProb_eq_card_mul, hw, ENNReal.coe_natCast]
  have h2 : ∑ A₀ ∈ good, w • μ A₀ = (1 - abortProb m₀ n q) • μGood := by
    have hcomp : good.card + bad.card = Fintype.card (Fin m₀ → Fin n → ZMod q) := by
      rw [← Finset.card_univ, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hsum : (good.card : ℝ≥0∞) * w + abortProb m₀ n q = 1 := by
      rw [abortProb_eq_card_mul, hw, ENNReal.coe_natCast, ← add_mul, ← Nat.cast_add, hcomp,
        ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
    rw [Finset.sum_congr rfl fun A₀ h ↦ by
        obtain ⟨idx, hi⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_filter.mp h).2
        exact congrArg (w • ·) (hGood A₀ idx hi),
      Finset.sum_const, ← smul_assoc, nsmul_eq_mul]
    ext S hS
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    push_cast
    rw [ENNReal.eq_sub_of_add_eq ((abortProb_le_one m₀ n q).trans_lt ENNReal.one_lt_top).ne hsum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun A₀ ↦ extractInvertibleSubmatrix m₀ n q A₀ = none), h1, h2]

private lemma unif_good_branch_eq {m₀ m' n q : ℕ} [NeZero q] (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx) :
    (((Measure.pi fun _ : Fin m₀ ↦ (volume : Measure UnitAddCircle)).prod
        (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q)).bind
      fun p ↦ compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs
        (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2)) =
      (Measure.pi fun _ : Fin m' ↦ unifTorusMeasure n q).map Sum.inr := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
  have hAbar : IsUnit Abar.det := (isUnit_det_of_extractInvertibleSubmatrix A₀ hsome).2.2
  have hκ : Measurable fun b₀ : Fin m₀ → UnitAddCircle ↦
      (ZLattice.discreteGaussian (gridLattice n q) s hs
        (WithLp.toLp 2 fun i ↦ unitCircleRep (b₀ (idx i)))).toMeasure :=
    (measurable_discreteGaussian_toMeasure _ s hs).comp <|
      (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ measurable_unitCircleRep.comp (measurable_pi_apply (idx i)))
  have hbr (p : (Fin m₀ → UnitAddCircle) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :
      compositeNormalFormKernel s hs (Fin.append (fun i ↦ (A₀ i, p.1 i)) p.2) =
        (ZLattice.discreteGaussian (gridLattice n q) s hs
          (WithLp.toLp 2 fun i ↦ unitCircleRep (p.1 (idx i)))).toMeasure.map
          fun w ↦ Sum.inr fun j ↦ normalFormSample Abar (gridMod q w.val) (p.2 j) := by
    simp [compositeNormalFormKernel, Abar, hsome]
  simp_rw [hbr]
  rw [bind_prod_map_kernel _ _ _ hκ
    (fun (w : ↥(gridLattice n q)) (r : Fin m' → (Fin n → ZMod q) × UnitAddCircle) ↦
      Sum.inr fun j ↦ normalFormSample Abar (gridMod q w.val) (r j))
    fun _ ↦ measurable_inr.comp (measurable_pi_iff.mpr fun _ ↦
      (measurable_normalFormSample _ _).comp (measurable_pi_apply _))]
  simp_rw [map_pi_normalFormSample, map_normalFormSample_unif hAbar, Measure.bind_const]
  rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
  simp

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
  have hsum := bind_pi_prefix_suffix_sum (m₀ := m₀) (m' := m') (n := n) (q := q)
    (volume : Measure UnitAddCircle) (fun _ u ↦ u) (fun _ ↦ measurable_id)
    (compositeNormalFormKernel s hs) (measurable_compositeNormalFormKernel s hs)
  rw [show ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
      (volume : Measure UnitAddCircle)).map (fun p ↦ (p.1, p.2)) = unifTorusMeasure n q by
    exact Measure.map_id] at hsum
  rw [hsum]
  refine sum_abort_and_good _ _ (fun A₀ hnone ↦ ?_) (fun A₀ _ ↦ unif_good_branch_eq s hs A₀)
  simp_rw [compositeNormalFormKernel_append_none s hs hnone, Measure.bind_const, measure_univ,
    one_smul]

private lemma torusLWEMeasure_eq_map_real {n q : ℕ} [NeZero q] (secret : Fin n → ZMod q)
    (α : ℝ) :
    torusLWEMeasure q secret α =
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure.prod
        (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal))).map
          fun p ↦ (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (secret i).val : ℕ) : ℝ) / q) +
            (p.2 : UnitAddCircle)) := by
  let ψ (p : (Fin n → ZMod q) × UnitAddCircle) :=
    (p.1, ↑(((∑ i : Fin n, (p.1 i).val * (secret i).val : ℕ) : ℝ) / q) + p.2)
  have hψ : Measurable ψ := measurable_fst.prodMk <| ((measurable_of_countable
    (f := fun a : Fin n → ZMod q ↦
      (↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) : UnitAddCircle))).comp
        measurable_fst).add measurable_snd
  have hmk : Measurable (fun x : ℝ ↦ (x : UnitAddCircle)) := (AddCircle.continuous_mk' 1).measurable
  dsimp only [torusLWEMeasure, torusGaussian]
  rw [← Measure.map_id (μ := (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).toMeasure),
    Measure.map_prod_map _ _ measurable_id hmk, Measure.map_map hψ (measurable_id.prodMap hmk),
    Measure.map_id]
  rfl

private lemma compositeNormalFormKernel_lwe_branch_eq {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (s : ℝ) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx)
    (p : (Fin m₀ → ℝ) × (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) :
    let ψ (a : Fin n → ZMod q) (e : ℝ) : UnitAddCircle :=
      ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) + (e : UnitAddCircle)
    let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
    compositeNormalFormKernel s hs (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2) =
      (ZLattice.discreteGaussian (gridLattice n q) s hs
          (WithLp.toLp 2 fun i ↦ p.1 (idx i))).toMeasure.map
        fun w' ↦ Sum.inr fun j ↦
          normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (p.2 j) := by
  intro ψ Abar
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  let k (i : Fin n) : ℤ := (exists_int_unitCircleRep_coe
    (((∑ j, (Abar i j).val * (secret j).val : ℕ) : ℝ) / q + p.1 (idx i))).choose
  let shiftVec (i : Fin n) : ℤ := ((∑ j, (Abar i j).val * (secret j).val : ℕ) : ℤ) + q * k i
  let shift : ↥(gridLattice n q) :=
    ⟨fracVecLin q shiftVec, (ModulusSwitch.mem_gridLattice_iff (q := q) _).mpr ⟨shiftVec, rfl⟩⟩
  have hc_eq : WithLp.toLp 2 (fun i ↦ unitCircleRep (ψ (A₀ (idx i)) (p.1 (idx i)))) =
      (WithLp.toLp 2 fun i ↦ p.1 (idx i)) + shift.val := by
    ext i
    have hk := (exists_int_unitCircleRep_coe
      (((∑ j, (Abar i j).val * (secret j).val : ℕ) : ℝ) / q + p.1 (idx i))).choose_spec
    simp only [ψ, ← AddCircle.coe_add]
    change unitCircleRep ↑(((∑ j, (Abar i j).val * (secret j).val : ℕ) : ℝ) / q + p.1 (idx i)) = _
    rw [hk]
    simp only [shift, fracVecLin, shiftVec, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.smul_apply, smul_eq_mul, toVecℤ, Abar, Matrix.of_apply, k]
    push_cast
    field_simp [hq0]
    ring
  simp_rw [compositeNormalFormKernel, show (fun i : Fin m₀ ↦
    (Fin.append (fun r ↦ (A₀ r, ψ (A₀ r) (p.1 r))) p.2 (Fin.castAdd m' i)).1) = A₀ from
    funext fun _ ↦ by simp, hsome, Fin.append_left, Fin.append_right]
  change (ZLattice.discreteGaussian _ s hs
    (WithLp.toLp 2 fun i ↦ unitCircleRep (ψ (A₀ (idx i)) (p.1 (idx i))))).toMeasure.map _ = _
  rw [hc_eq, ← ZLattice.map_add_discreteGaussian _ s hs _ shift,
    ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext w'
  obtain ⟨u, hu⟩ := (ModulusSwitch.mem_gridLattice_iff (q := q) w'.val).mp w'.property
  have hmod : gridMod q (w'.val + fracVecLin q shiftVec) = gridMod q w'.val + Abar *ᵥ secret := by
    rw [hu, ← map_add, gridMod_fracVecLin, gridMod_fracVecLin]
    funext i
    simp [shiftVec, Matrix.mulVec, dotProduct]
  simp [shift, hmod, Abar]

private lemma lwe_good_branch_eq {m₀ m' n q : ℕ} [NeZero q] (secret : Fin n → ZMod q)
    (α s : ℝ) (hα : 0 < α) (hs : 0 < s)
    (A₀ : Fin m₀ → Fin n → ZMod q) {idx : Fin n → Fin m₀}
    (hsome : extractInvertibleSubmatrix m₀ n q A₀ = some idx) :
    let ψ (a : Fin n → ZMod q) (e : ℝ) : UnitAddCircle :=
      ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) + (e : UnitAddCircle)
    (((Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).prod
        (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q secret α)).bind
      fun p ↦ compositeNormalFormKernel s hs
        (Fin.append (fun i ↦ (A₀ i, ψ (A₀ i) (p.1 i))) p.2)) =
      (gaussianAddDiscreteMeasure (gridLattice n q) α s hα hs).bind
        fun w' ↦ (Measure.pi fun _ : Fin m' ↦
          torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr := by
  intro ψ
  have ⟨_, hidx, hAbar⟩ := isUnit_det_of_extractInvertibleSubmatrix A₀ hsome
  have hproj : Measurable fun e₀ : Fin m₀ → ℝ ↦ fun i : Fin n ↦ e₀ (idx i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)
  have htoLp : Measurable (WithLp.toLp (2 : ℝ≥0∞) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hdisc := measurable_discreteGaussian_toMeasure (gridLattice n q) s hs
  let Abar : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun i ↦ A₀ (idx i)
  have hbr := funext <|
    compositeNormalFormKernel_lwe_branch_eq (m₀ := m₀) (m' := m') secret s hs A₀ hsome
  rw [hbr]
  have hbp := bind_prod_map_kernel
    (Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal))
    (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q secret α)
    (fun e₀ ↦ (ZLattice.discreteGaussian (gridLattice n q) s hs
      (WithLp.toLp 2 fun i ↦ e₀ (idx i))).toMeasure)
    (hdisc.comp (htoLp.comp hproj))
    (fun (w' : ↥(gridLattice n q)) (r : Fin m' → (Fin n → ZMod q) × UnitAddCircle) ↦
      Sum.inr (α := Unit) fun j ↦ normalFormSample Abar (gridMod q w'.val + Abar *ᵥ secret) (r j))
    fun _ ↦ measurable_inr.comp (measurable_pi_iff.mpr fun _ ↦
      (measurable_normalFormSample _ _).comp (measurable_pi_apply _))
  refine hbp.trans ?_
  have hfirst : (Measure.pi fun _ : Fin m₀ ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).bind
      (fun e₀ ↦ (ZLattice.discreteGaussian (gridLattice n q) s hs
        (WithLp.toLp 2 fun i ↦ e₀ (idx i))).toMeasure) =
      gaussianAddDiscreteMeasure (gridLattice n q) α s hα hs := by
    rw [← Measure.bind_map (f := fun e₀ : Fin m₀ → ℝ ↦ WithLp.toLp 2 fun i ↦ e₀ (idx i))
        (g := fun x ↦ (ZLattice.discreteGaussian _ s hs x).toMeasure)
        (htoLp.comp hproj).aemeasurable hdisc.aemeasurable]
    rw [show Measure.map (fun e₀ : Fin m₀ → ℝ ↦ WithLp.toLp 2 fun i ↦ e₀ (idx i)) _ =
        Measure.map (WithLp.toLp 2) (Measure.map (fun e₀ : Fin m₀ → ℝ ↦ fun i ↦ e₀ (idx i)) _) from
      (Measure.map_map htoLp hproj).symm,
      map_proj_injective_pi _ hidx, ← continuousGaussianMeasure_eq_map_toLp n hα]
    rfl
  rw [hfirst]
  refine congrArg (Measure.bind _) (funext fun w' ↦ ?_)
  rw [map_pi_normalFormSample, map_normalFormSample_torusLWEMeasure hAbar secret]

/-- Rewrite the output of `compositeNormalFormKernel` on torus-LWE inputs as an abort/success
mixture. -/
private lemma lwe_bind_branch_eq {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α s : ℝ) (hα : 0 < α) (hs : 0 < s) :
    (Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
        (compositeNormalFormKernel (m₀ := m₀) (m' := m') s hs) =
      abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) •
          ((gaussianAddDiscreteMeasure (gridLattice n q) α s hα hs).bind fun w' ↦
            (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr) := by
  let ψ (a : Fin n → ZMod q) (e : ℝ) : UnitAddCircle :=
    ↑(((∑ i : Fin n, (a i).val * (secret i).val : ℕ) : ℝ) / q) + (e : UnitAddCircle)
  have hsum := bind_pi_prefix_suffix_sum (m₀ := m₀) (m' := m') (n := n) (q := q)
    (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)) ψ
    (fun _ ↦ measurable_const.add (AddCircle.continuous_mk' 1).measurable)
    (compositeNormalFormKernel s hs) (measurable_compositeNormalFormKernel s hs)
  rw [← torusLWEMeasure_eq_map_real secret α] at hsum
  rw [hsum]
  refine sum_abort_and_good _ _ (fun A₀ hnone ↦ ?_)
    (fun A₀ _ ↦ lwe_good_branch_eq secret α s hα hs A₀)
  simp_rw [compositeNormalFormKernel_append_none s hs hnone, Measure.bind_const, measure_univ,
    one_smul]

/-- BLPRS13 Composite-Modulus LWE Normal Form ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 2.12, pp. 7–8): running `compositeNormalFormKernel` on `m₀ + m'` torus-LWE samples with
arbitrary fixed secret `secret` produces an output within total variation distance
`(1 - abortProb) * (16 * ε)` of the mixture that aborts with probability `abortProb` and otherwise
outputs `m'` LWE samples with secret distributed as `D_{ℤⁿ, q √(α² + s²)} mod q`. (The source
restricts to `ε < 1 / 2`, where the bound is nontrivial; the proof requires only `0 < ε`.) -/
theorem tvDist_bind_compositeNormalFormKernel_lwe_le {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α s ε : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hε : 0 < ε)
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
  intro hσ νIdeal
  let L := gridLattice n q
  have _ : IsZLattice ℝ L := isZLattice_gridLattice (NeZero.pos q)
  have hβ : 0 < √(α ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  let κ : L → Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) := fun w' ↦
    (Measure.pi fun _ : Fin m' ↦ torusLWEMeasure q (gridMod q w'.val) α).map Sum.inr
  have hId : (lweSecretMixture m' q
      (normalFormSecretPMF n q ((q : ℝ) * √(α ^ 2 + s ^ 2)) hσ) α).map Sum.inr =
      (ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure.bind κ := by
    rw [lweSecretMixture, ← map_gridMod_discreteGaussian_gridLattice √(α ^ 2 + s ^ 2) hβ,
      ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_bind (measurable_of_countable _).aemeasurable measurable_inr.aemeasurable,
      Measure.bind_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
  let c : ℝ≥0 := (1 - abortProb m₀ n q).toNNReal
  have hc_ne : 1 - abortProb m₀ n q ≠ ⊤ := (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hc_coe : (c : ℝ≥0∞) = 1 - abortProb m₀ n q := ENNReal.coe_toNNReal hc_ne
  have hc_real : (c : ℝ) = 1 - (abortProb m₀ n q).toReal := by
    have hle := abortProb_le_one m₀ n q
    change (1 - abortProb m₀ n q).toReal = 1 - (abortProb m₀ n q).toReal
    ennreal_to_real
  have _ : IsProbabilityMeasure ((gaussianAddDiscreteMeasure L α s hα hs).bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  have _ : IsProbabilityMeasure
      ((ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  have _ : IsFiniteMeasure (abortProb m₀ n q •
      Measure.dirac (Sum.inl () : Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle))) :=
    ⟨by simp [((abortProb_le_one m₀ n q).trans_lt ENNReal.one_lt_top)]⟩
  rw [lwe_bind_branch_eq secret α s hα hs]
  dsimp only [νIdeal]
  rw [hId, ← hc_coe]
  calc tvDist _ _
      ≤ tvDist (abortProb m₀ n q • Measure.dirac (Sum.inl ()))
          (abortProb m₀ n q • Measure.dirac (Sum.inl ())) +
        tvDist (c • (gaussianAddDiscreteMeasure L α s hα hs).bind κ)
          (c • (ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure.bind κ) :=
        tvDist_add_le _ _ _ _
    _ = (c : ℝ) * tvDist ((gaussianAddDiscreteMeasure L α s hα hs).bind κ)
          ((ZLattice.discreteGaussian L √(α ^ 2 + s ^ 2) hβ 0).toMeasure.bind κ) := by
        rw [tvDist_self, zero_add, tvDist_nnreal_smul]
    _ ≤ (1 - (abortProb m₀ n q).toReal) * (16 * ε) := by
        rw [hc_real]
        exact mul_le_mul_of_nonneg_left
          ((tvDist_bind_left_le _ _ κ (measurable_of_countable _)).trans
            (tvDist_gaussianAddDiscreteMeasure_le L α s ε hα hs hε hη)) (by linarith [c.coe_nonneg])

/-- Self-parameter specialization (`s = α`) of `tvDist_bind_compositeNormalFormKernel_lwe_le`,
yielding secret law `D_{ℤⁿ, √2 q α} mod q` ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 2.12, p. 8). -/
theorem tvDist_bind_compositeNormalFormKernel_lwe_self_le {m₀ m' n q : ℕ} [NeZero q]
    (secret : Fin n → ZMod q) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε)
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
  simpa only [normalFormSecretPMF_self_eq hα] using
    tvDist_bind_compositeNormalFormKernel_lwe_le (m₀ := m₀) (m' := m') secret α α ε hα hα hε hη

private lemma isProbabilityMeasure_abortMixture {m₀ n q : ℕ} [NeZero q] {α : Type*}
    [MeasurableSpace α] (M : Measure α) [IsProbabilityMeasure M] :
    IsProbabilityMeasure
      (abortProb m₀ n q • Measure.dirac (Sum.inl ()) + (1 - abortProb m₀ n q) • M.map Sum.inr) :=
  ⟨by simp [add_tsub_cancel_of_le (abortProb_le_one m₀ n q)]⟩

private lemma integral_abort_good_mixture {m₀ m' n q : ℕ} [NeZero q]
    (D : (Fin m' → (Fin n → ZMod q) × UnitAddCircle) → ℝ)
    (hD_meas : Measurable D) (hD01 : ∀ y, D y ∈ Set.Icc (0 : ℝ) 1)
    (M : Measure (Fin m' → (Fin n → ZMod q) × UnitAddCircle)) [IsProbabilityMeasure M] :
    ∫ o, Sum.elim (fun _ : Unit ↦ (0 : ℝ)) D o ∂(abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
        (1 - abortProb m₀ n q) • M.map Sum.inr) =
      (1 - (abortProb m₀ n q).toReal) * ∫ y, D y ∂M := by
  let D_opt := Sum.elim (fun _ : Unit ↦ (0 : ℝ)) D
  have hD_opt_meas : Measurable D_opt := measurable_const.sumElim hD_meas
  have hint (ρ : Measure (Unit ⊕ (Fin m' → (Fin n → ZMod q) × UnitAddCircle)))
      [IsProbabilityMeasure ρ] : Integrable D_opt ρ :=
    Integrable.of_bound hD_opt_meas.aestronglyMeasurable 1 <| ae_of_all ρ fun o ↦ by
      cases o with
      | inl _ => simp [D_opt]
      | inr y =>
          rw [show D_opt (Sum.inr y) = D y from rfl, Real.norm_eq_abs, abs_of_nonneg (hD01 y).1]
          exact (hD01 y).2
  rw [integral_add_measure
      ((hint _).smul_measure ((abortProb_le_one m₀ n q).trans_lt ENNReal.one_lt_top).ne)
      ((hint _).smul_measure (tsub_le_self.trans_lt ENNReal.one_lt_top).ne),
    integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hD_opt_meas.stronglyMeasurable,
    integral_map measurable_inr.aemeasurable hD_opt_meas.aestronglyMeasurable]
  simp only [D_opt, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero, zero_add]
  have hle := abortProb_le_one m₀ n q
  ennreal_to_real

/-- Distinguishing-advantage reduction for composite-modulus LWE normal form
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.12, pp. 7–8): for any measurable
`[0, 1]`-valued distinguisher `D` against `lweSecretMixture` (`D_{ℤⁿ, q √(α² + s²)} mod q`)
vs uniform, running `D` on non-abort outputs (`0` on abort) preserves advantage up to
`(|advNormal| - 8 * ε) / 4`. -/
theorem distinguishing_advantage_compositeNormalForm {m₀ m' n q : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀)
    (secret : Fin n → ZMod q) (α s ε : ℝ)
    (hα : 0 < α) (hs : 0 < s) (hε : 0 < ε)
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
  let νIdeal := abortProb m₀ n q • Measure.dirac (Sum.inl ()) +
    (1 - abortProb m₀ n q) • μTarget.map Sum.inr
  let μLWE_red := (Measure.pi fun _ : Fin (m₀ + m') ↦ torusLWEMeasure q secret α).bind
    (compositeNormalFormKernel s hs)
  have _ : IsProbabilityMeasure μTarget := isProbabilityMeasure_lweSecretMixture m' q _ α
  have _ : IsProbabilityMeasure νIdeal := isProbabilityMeasure_abortMixture μTarget
  have _ : IsProbabilityMeasure μLWE_red := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ
      (measurable_compositeNormalFormKernel s hs).aemeasurable]
    simp [fun x ↦ (isProbabilityMeasure_compositeNormalFormKernel s hs x).measure_univ]⟩
  have hD_opt_01 (o) : D_opt o ∈ Set.Icc (0 : ℝ) 1 := by
    cases o with | inl _ => simp [D_opt] | inr y => exact hD01 y
  have htv_int : |∫ o, D_opt o ∂μLWE_red - ∫ o, D_opt o ∂νIdeal| ≤ (1 - p) * (8 * ε) := by
    have h1 := abs_integral_sub_le_tvDist_div_two μLWE_red νIdeal
      (measurable_const.sumElim hD_meas) hD_opt_01
    have h2 := tvDist_bind_compositeNormalFormKernel_lwe_le (m₀ := m₀) (m' := m')
      secret α s ε hα hs hε hη
    linarith
  have hUnif_int : ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
      (compositeNormalFormKernel s hs)) = (1 - p) * ∫ y, D y ∂μUnif' := by
    rw [bind_compositeNormalFormKernel_unif]
    exact integral_abort_good_mixture D hD_meas hD01 μUnif'
  have hId_int : ∫ o, D_opt o ∂νIdeal = (1 - p) * ∫ y, D y ∂μTarget :=
    integral_abort_good_mixture D hD_meas hD01 μTarget
  have htri := abs_sub_le (∫ o, D_opt o ∂νIdeal) (∫ o, D_opt o ∂μLWE_red)
    (∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦ unifTorusMeasure n q).bind
      (compositeNormalFormKernel s hs)))
  rw [abs_sub_comm (∫ o, D_opt o ∂νIdeal) (∫ o, D_opt o ∂μLWE_red)] at htri
  have heq : |∫ o, D_opt o ∂νIdeal - ∫ o, D_opt o ∂((Measure.pi fun _ : Fin (m₀ + m') ↦
        unifTorusMeasure n q).bind (compositeNormalFormKernel s hs))| =
      (1 - p) * |∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| := by
    rw [hId_int, hUnif_int, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
  by_cases hadv : 8 * ε ≤ |∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'|
  · nlinarith
  · exact (by linarith : (|∫ y, D y ∂μTarget - ∫ y, D y ∂μUnif'| - 8 * ε) / 4 ≤ 0).trans
      (abs_nonneg _)

/-- Self-parameter specialization (`s = α`) of `distinguishing_advantage_compositeNormalForm`. -/
theorem distinguishing_advantage_compositeNormalForm_self {m₀ m' n q : ℕ} [NeZero q]
    (hq : 25 ≤ q) (hn : 1 ≤ n) (hm₀ : blprsPrefixLen n q ≤ m₀)
    (secret : Fin n → ZMod q) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε)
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
  simpa only [normalFormSecretPMF_self_eq hα] using
    distinguishing_advantage_compositeNormalForm (m₀ := m₀) (m' := m') hq hn hm₀
      secret α α ε hα hα hε hη D hD_meas hD01

section Examples

private lemma blprsPrefixLen_2_30_le : blprsPrefixLen 2 30 ≤ 40 := by
  have he1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog30 : Real.log 30 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    nlinarith [pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 4 ≠ 0)]
  have hloglog : Real.log (Real.log 30) < 2 :=
    (Real.log_lt_iff_lt_exp (Real.log_pos (by norm_num))).mpr <| by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      nlinarith [pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 2 ≠ 0)]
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
      (by norm_num) hsm D hD_meas hD01

end Examples

end CompositeNormalFormKernelAndTheorem

end Cslib.Crypto.LWE.CompositeNormalForm
