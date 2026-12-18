/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.QualityAndPeikert
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Mixture
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Prod
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Ellipsoidal Gaussian Convolution and Torus Tiling (Internal)

Ellipsoidal Gaussian integral representations, Riemann-sum bounds, and multi-dimensional torus
tiling identities for the uniform `extLWE` reduction.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
/-! ## Section 4: Ellipsoidal Convolution, Torus Tiling, and `Unif` TV Bound -/

lemma peikert_sample_lower_bound_center {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology ↥L] [IsZLattice ℝ L]
    {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (hε : 0 < ε) (hη : ZLattice.smoothingParameter L ε ≤ s) (c : E) (z : ↥L) :
    ENNReal.ofReal (ZLattice.covolume L volume / (t ^ Module.finrank ℝ E * (1 + ε)) *
        gaussianWeight t ((z : E) - c)) ≤
      ∫⁻ x : E, (ZLattice.discreteGaussian L s hs (c + x)) z *
        ENNReal.ofReal (gaussianWeight r x / r ^ Module.finrank ℝ E) ∂volume := by
  let d := Module.finrank ℝ E
  let u : ℝ := r * s / t
  have hu : 0 < u := div_pos (mul_pos hr hs) ht
  have hcov_nonneg : 0 ≤ ZLattice.covolume L volume := (ZLattice.covolume_pos L volume).le
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  let c_s : ℝ := (s ^ d / ZLattice.covolume L volume) * (1 + ε)
  have hpt (x : E) :
      ENNReal.ofReal (ZLattice.covolume L volume / (r ^ d * s ^ d * (1 + ε)) *
          gaussianWeight t ((z : E) - c)) *
        ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • ((z : E) - c))) ≤
      (ZLattice.discreteGaussian L s hs (c + x)) z *
        ENNReal.ofReal (gaussianWeight r x / r ^ d) := by
    have hmass_bd :=
      (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le L s hs ε hε hη (c + x)).2
    have hmass_pos := ZLattice.gaussianMass_pos L s hs (c + x)
    have hdiv1 : 0 ≤ gaussianWeight s ((z : E) - (c + x)) / ZLattice.gaussianMass L s (c + x) :=
      div_nonneg (ProbabilityTheory.gaussianWeight_pos s _).le hmass_pos.le
    have hdiv2 : 0 ≤ gaussianWeight r x / r ^ d :=
      div_nonneg (ProbabilityTheory.gaussianWeight_pos r x).le (pow_nonneg hr.le d)
    rw [ZLattice.discreteGaussian_apply, ← ENNReal.ofReal_div_of_pos hmass_pos,
      ← ENNReal.ofReal_mul hdiv1,
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hcov_nonneg (by positivity))
        (ProbabilityTheory.gaussianWeight_pos t _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv_le : gaussianWeight s ((z : E) - (c + x)) / c_s ≤
        gaussianWeight s ((z : E) - (c + x)) / ZLattice.gaussianMass L s (c + x) :=
      div_le_div_of_nonneg_left (ProbabilityTheory.gaussianWeight_pos s _).le hmass_pos hmass_bd
    have hmul_le := mul_le_mul_of_nonneg_right hdiv_le hdiv2
    refine le_of_eq_of_le ?_ hmul_le
    have hsub : (z : E) - (c + x) = ((z : E) - c) - x := by abel
    rw [hsub, div_mul_div_comm, gaussianWeight_complete_square hr hs ht ht2 ((z : E) - c) x]
    dsimp only [c_s, u]; field_simp
  have hint_u : ∫⁻ x : E, ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • ((z : E) - c)))
      ∂volume = ENNReal.ofReal (u ^ d) := by
    have hg_int : Integrable (fun x : E => gaussianWeight u (x - (r ^ 2 / t ^ 2) • ((z : E) - c)))
        volume := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.integrable_comp
          ((ProbabilityTheory.integrable_gaussianWeight u hu).comp_sub_right
            ((r ^ 2 / t ^ 2) • ((z : E) - c)))
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun _ =>
      (ProbabilityTheory.gaussianWeight_pos u _).le)]
    congr 1
    rw [integral_sub_right_eq_self (gaussianWeight u) ((r ^ 2 / t ^ 2) • ((z : E) - c)),
      ProbabilityTheory.integral_gaussianWeight u hu]
  have h_const : ENNReal.ofReal (ZLattice.covolume L volume / (t ^ d * (1 + ε)) *
      gaussianWeight t ((z : E) - c)) =
      ENNReal.ofReal (ZLattice.covolume L volume / (r ^ d * s ^ d * (1 + ε)) *
          gaussianWeight t ((z : E) - c)) * ENNReal.ofReal (u ^ d) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hcov_nonneg (by positivity))
      (ProbabilityTheory.gaussianWeight_pos t _).le)]
    congr 1; dsimp only [u]; rw [div_pow, mul_pow]; field_simp
  have hmeas_u : Measurable fun x : E =>
      ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • ((z : E) - c))) :=
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight u).measurable.comp (measurable_id.sub_const _))
  rw [h_const, ← hint_u, ← lintegral_const_mul _ hmeas_u]
  exact lintegral_mono hpt

private lemma gaussian_1d_conv_integral {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (ht2 : t ^ 2 = r ^ 2 + a ^ 2) (z : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight a (z - x) / a) *
        ENNReal.ofReal (gaussianWeight r x / r) ∂volume =
      ENNReal.ofReal (gaussianWeight t z / t) := by
  let u : ℝ := r * a / t
  have hu : 0 < u := div_pos (mul_pos hr ha) ht
  have hpt (x : ℝ) :
      ENNReal.ofReal (gaussianWeight a (z - x) / a) * ENNReal.ofReal (gaussianWeight r x / r) =
        ENNReal.ofReal (gaussianWeight t z / (r * a)) *
          ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • z)) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (ProbabilityTheory.gaussianWeight_pos a _).le ha.le),
      ← ENNReal.ofReal_mul (div_nonneg (ProbabilityTheory.gaussianWeight_pos t _).le
        (by positivity))]
    congr 1
    rw [div_mul_div_comm, gaussianWeight_complete_square hr ha ht ht2 z x]
    dsimp only [u]; ring
  simp_rw [hpt]
  have hmeas : Measurable fun x : ℝ =>
      ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • z)) :=
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.continuous_gaussianWeight u).measurable.comp (measurable_id.sub_const _))
  rw [lintegral_const_mul _ hmeas]
  have hint_u : ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight u (x - (r ^ 2 / t ^ 2) • z)) ∂volume =
      ENNReal.ofReal u := by
    have hg : Integrable (fun x : ℝ => gaussianWeight u (x - (r ^ 2 / t ^ 2) • z)) volume := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.integrable_comp
          ((ProbabilityTheory.integrable_gaussianWeight u hu).comp_sub_right ((r ^ 2 / t ^ 2) • z))
    rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun _ =>
      (ProbabilityTheory.gaussianWeight_pos u _).le)]
    congr 1
    rw [integral_sub_right_eq_self (gaussianWeight u) ((r ^ 2 / t ^ 2) • z)]
    simpa [Module.finrank_self] using ProbabilityTheory.integral_gaussianWeight (E := ℝ) u hu
  rw [hint_u, ← ENNReal.ofReal_mul (div_nonneg (ProbabilityTheory.gaussianWeight_pos t _).le
    (by positivity))]
  congr 1; dsimp only [u]; field_simp

private lemma gram_isHermitian {m : ℕ} (U' : Matrix (Fin m) (Fin (m - 1)) ℝ) :
    (U'ᵀ * U').IsHermitian := by
  ext i j
  simp [Matrix.mul_apply, mul_comm]

private lemma gram_eigenvalues_pos_and_le {m : ℕ} {z : Fin m → ℤ} {ξ : ℝ} (hξ : 0 ≤ ξ)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (k : Fin (m - 1)) :
    0 < (gram_isHermitian (castRealMat (dropFirstCol U))).eigenvalues k ∧
      (gram_isHermitian (castRealMat (dropFirstCol U))).eigenvalues k ≤ ξ ^ 2 := by
  let U' := castRealMat (dropFirstCol U)
  let G := U'ᵀ * U'
  have hG : G.IsHermitian := gram_isHermitian U'
  let v : Fin (m - 1) → ℝ := (hG.eigenvectorBasis k).ofLp
  have heig : hG.eigenvalues k = (U' *ᵥ v) ⬝ᵥ (U' *ᵥ v) := by
    rw [hG.eigenvalues_eq k, RCLike.re_to_real, star_trivial]
    change v ⬝ᵥ (U'ᵀ * U') *ᵥ v = (U' *ᵥ v) ⬝ᵥ (U' *ᵥ v)
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hnorm1 : ‖hG.eigenvectorBasis k‖ = 1 := hG.eigenvectorBasis.orthonormal.norm_eq_one k
  have hv0 : v ≠ 0 := by
    intro hvz
    have : hG.eigenvectorBasis k = 0 := PiLp.ext fun j => congrFun hvz j
    rw [this, norm_zero] at hnorm1; norm_num at hnorm1
  have hUw0 : U' *ᵥ v ≠ 0 := fun h => hv0 (dropFirstCol_mulVec_inj hU.left v h)
  have hpos : 0 < hG.eigenvalues k := by
    rw [heig]
    have hsq : (U' *ᵥ v) ⬝ᵥ (U' *ᵥ v) = ‖WithLp.toLp 2 (U' *ᵥ v)‖ ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, dotProduct, sq] using
        (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (U' *ᵥ v))).symm
    rw [hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h => hUw0 (congrArg WithLp.ofLp h))
  have hle : hG.eigenvalues k ≤ ξ ^ 2 := by
    rw [heig]
    have hsq : (U' *ᵥ v) ⬝ᵥ (U' *ᵥ v) = ‖WithLp.toLp 2 (U' *ᵥ v)‖ ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, dotProduct, sq] using
        (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (U' *ᵥ v))).symm
    rw [hsq]
    have hnb := norm_mulVec_dropFirstCol_le hξ hU v
    have hnv : ‖WithLp.toLp 2 v‖ = 1 := hnorm1
    rw [hnv, mul_one] at hnb
    exact (sq_le_sq₀ (norm_nonneg _) hξ).mpr hnb
  exact ⟨hpos, hle⟩

private lemma gram_norm_sq_eq_sum_eigenvalues {m : ℕ} (U' : Matrix (Fin m) (Fin (m - 1)) ℝ)
    (w' : Fin (m - 1) → ℝ) :
    let hG := gram_isHermitian U'
    ‖WithLp.toLp 2 (U' *ᵥ w')‖ ^ 2 =
      ∑ k : Fin (m - 1), hG.eigenvalues k *
        ((hG.eigenvectorBasis.repr (WithLp.toLp 2 w')).ofLp k) ^ 2 := by
  intro hG
  let b := hG.eigenvectorBasis
  let c := b.repr (WithLp.toLp 2 w')
  have hsum_w : WithLp.toLp 2 w' = ∑ k : Fin (m - 1), c.ofLp k • b k := by
    simpa [c, OrthonormalBasis.repr_apply_apply] using (b.sum_repr' (WithLp.toLp 2 w')).symm
  have hG_mul : (U'ᵀ * U') *ᵥ w' =
      ∑ k : Fin (m - 1), (hG.eigenvalues k * c.ofLp k) • (b k).ofLp := by
    have hwl : w' = ∑ k : Fin (m - 1), c.ofLp k • (b k).ofLp := by
      have := congrArg WithLp.ofLp hsum_w; simpa using this
    conv_lhs => rw [hwl]
    have hm_sum : ∀ (s : Finset (Fin (m - 1))) (v : Fin (m - 1) → Fin (m - 1) → ℝ),
        (U'ᵀ * U') *ᵥ (∑ k ∈ s, v k) = ∑ k ∈ s, (U'ᵀ * U') *ᵥ (v k) := by
      intro s v; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.mulVec_add, ih]
    rw [hm_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, show (U'ᵀ * U') *ᵥ (b k).ofLp = hG.eigenvalues k • (b k).ofLp from
      by simpa [b] using hG.mulVec_eigenvectorBasis k, smul_smul, mul_comm]
  have hnorm_sq : ‖WithLp.toLp 2 (U' *ᵥ w')‖ ^ 2 = w' ⬝ᵥ (U'ᵀ * U') *ᵥ w' := by
    have h1 : ‖WithLp.toLp 2 (U' *ᵥ w')‖ ^ 2 = (U' *ᵥ w') ⬝ᵥ (U' *ᵥ w') := by
      simpa [EuclideanSpace.norm_sq_eq, dotProduct, sq] using
        EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (U' *ᵥ w'))
    rw [h1, show (U' *ᵥ w') ⬝ᵥ (U' *ᵥ w') = w' ⬝ᵥ (U'ᵀ * U') *ᵥ w' from by
      symm; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w', Matrix.vecMul_transpose]]
  rw [hnorm_sq, hG_mul]
  have h_inn : w' ⬝ᵥ (∑ k : Fin (m - 1), (hG.eigenvalues k * c.ofLp k) • (b k).ofLp) =
      inner ℝ (WithLp.toLp 2 w')
        (WithLp.toLp 2 (∑ k : Fin (m - 1), (hG.eigenvalues k * c.ofLp k) • (b k).ofLp)) := by
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  rw [h_inn]
  have hlp : WithLp.toLp 2 (∑ k : Fin (m - 1), (hG.eigenvalues k * c.ofLp k) • (b k).ofLp) =
      ∑ k : Fin (m - 1), (hG.eigenvalues k * c.ofLp k) • b k := by
    ext j; simp
  rw [hlp, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right]
  have hinner : inner ℝ (WithLp.toLp 2 w') (b k) = c.ofLp k := by
    rw [real_inner_comm, ← OrthonormalBasis.repr_apply_apply b]
  rw [hinner]; ring

lemma continuous_mulVec_const {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Continuous fun v : Fin k → ℝ => A *ᵥ v :=
  continuous_pi fun _ => continuous_finsetSum Finset.univ fun j _ =>
    continuous_const.mul (continuous_apply j)

private lemma ellipsoid_gaussian_integral_eq {m : ℕ} {z : Fin m → ℤ} {ξ t : ℝ} (hξ : 0 < ξ)
    (ht : 0 < t) {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) :
    let hG := gram_isHermitian (castRealMat (dropFirstCol U))
    ∫⁻ w' : Fin (m - 1) → ℝ,
        ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((castRealMat (dropFirstCol U)) *ᵥ w')))
        ∂volume =
      ENNReal.ofReal (∏ k : Fin (m - 1), t / √(hG.eigenvalues k)) := by
  intro hG
  let U' := castRealMat (dropFirstCol U)
  let b := hG.eigenvectorBasis
  let Ψ : (Fin (m - 1) → ℝ) → (Fin (m - 1) → ℝ) :=
    fun w' => (b.repr (WithLp.toLp 2 w')).ofLp
  let Φ_inv : (Fin (m - 1) → ℝ) → (Fin (m - 1) → ℝ) :=
    fun u => (b.repr.symm (WithLp.toLp 2 u)).ofLp
  have hΦ_mp : MeasurePreserving Φ_inv volume volume :=
    ((PiLp.volume_preserving_ofLp (Fin (m - 1))).comp b.repr.symm.measurePreserving).comp
      (PiLp.volume_preserving_toLp (Fin (m - 1)))
  have hΦ_comp : ∀ u, Ψ (Φ_inv u) = u := fun u => by simp [Ψ, Φ_inv]
  have heq : ∀ u : Fin (m - 1) → ℝ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ (Φ_inv u)))) =
        ∏ k : Fin (m - 1), ENNReal.ofReal (gaussianWeight (t / √(hG.eigenvalues k)) (u k)) := by
    intro u
    have hlam (k : Fin (m - 1)) : 0 < hG.eigenvalues k :=
      (gram_eigenvalues_pos_and_le hξ.le hU k).1
    have hPhi_k (k : Fin (m - 1)) :
        (hG.eigenvectorBasis.repr (WithLp.toLp 2 (Φ_inv u))).ofLp k = u k := by
      simp [Φ_inv, b]
    have hgw_prod : gaussianWeight t (WithLp.toLp 2 (U' *ᵥ Φ_inv u)) =
        ∏ k : Fin (m - 1), gaussianWeight (t / √(hG.eigenvalues k)) (u k) := by
      simp only [gaussianWeight, Real.norm_eq_abs, sq_abs]
      rw [gram_norm_sq_eq_sum_eigenvalues U' (Φ_inv u), Finset.mul_sum, Finset.sum_div,
        ← Real.exp_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hPhi_k, div_pow, Real.sq_sqrt (hlam k).le]; field_simp
    rw [hgw_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun k _ => (ProbabilityTheory.gaussianWeight_pos _ _).le
  have hmeas_g : Measurable fun w' : Fin (m - 1) → ℝ =>
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w'))) :=
    ENNReal.measurable_ofReal.comp ((ProbabilityTheory.continuous_gaussianWeight t).measurable.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
        (continuous_mulVec_const U').measurable))
  change ∫⁻ w' : Fin (m - 1) → ℝ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w'))) ∂volume = _
  rw [← hΦ_mp.lintegral_comp hmeas_g]
  simp_rw [heq]
  have hvol : (volume : Measure (Fin (m - 1) → ℝ)) = Measure.pi fun _ => volume :=
    MeasureTheory.volume_pi
  have hf_k (k : Fin (m - 1)) :
      Measurable fun x : ℝ => ENNReal.ofReal (gaussianWeight (t / √(hG.eigenvalues k)) x) :=
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.continuous_gaussianWeight _).measurable
  rw [hvol, lintegral_pi_prod_eq_prod _ _ hf_k]
  have h1d (k : Fin (m - 1)) :
      ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight (t / √(hG.eigenvalues k)) x) ∂volume =
        ENNReal.ofReal (t / √(hG.eigenvalues k)) := by
    have hlam_pos : 0 < hG.eigenvalues k := (gram_eigenvalues_pos_and_le hξ.le hU k).1
    have hsig : 0 < t / √(hG.eigenvalues k) := div_pos ht (Real.sqrt_pos.mpr hlam_pos)
    have hint := ProbabilityTheory.integral_gaussianWeight (E := ℝ) (t / √(hG.eigenvalues k)) hsig
    simp only [Module.finrank_self, pow_one] at hint
    have hg : Integrable (fun x : ℝ => gaussianWeight (t / √(hG.eigenvalues k)) x) volume := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        Complex.reCLM.integrable_comp (ProbabilityTheory.integrable_gaussianWeight (E := ℝ) _ hsig)
    rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall fun _ =>
      (ProbabilityTheory.gaussianWeight_pos _ _).le), hint]
  simp_rw [h1d]
  exact (ENNReal.ofReal_prod_of_nonneg fun k _ => div_nonneg ht.le (Real.sqrt_nonneg _)).symm

private lemma ellipsoid_gaussian_conv_rep {m : ℕ} {z : Fin m → ℤ} {ξ α s_p : ℝ}
    (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p) {U : Matrix (Fin m) (Fin m) ℤ}
    (hU : IsQualityBasis z ξ U) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let U' := castRealMat (dropFirstCol U)
    let hG := gram_isHermitian U'
    let I_0 := ∏ k : Fin (m - 1), t / √(hG.eigenvalues k)
    ∃ μ_Q : Measure (Fin (m - 1) → ℝ), IsProbabilityMeasure μ_Q ∧
      ∀ w' : Fin (m - 1) → ℝ,
        ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w')) / I_0) =
          ∫⁻ δ : Fin (m - 1) → ℝ,
            ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 (w' - δ)) / α ^ (m - 1)) ∂μ_Q := by
  intro t U' hG I_0
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = (ξ * α) ^ 2 + s_p ^ 2 := Real.sq_sqrt (by positivity)
  let r_k : Fin (m - 1) → ℝ := fun k => √(t ^ 2 / hG.eigenvalues k - α ^ 2)
  have hr_sub (k : Fin (m - 1)) : 0 < t ^ 2 / hG.eigenvalues k - α ^ 2 := by
    have ⟨hpos, hle⟩ := gram_eigenvalues_pos_and_le hξ.le hU k
    refine sub_pos.mpr ((lt_div_iff₀ hpos).mpr ?_)
    have h1 : α ^ 2 * hG.eigenvalues k ≤ α ^ 2 * ξ ^ 2 :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg α)
    have h2 : α ^ 2 * ξ ^ 2 < t ^ 2 := by nlinarith [sq_pos_of_pos hs_p]
    linarith
  have hr_pos (k : Fin (m - 1)) : 0 < r_k k := Real.sqrt_pos.mpr (hr_sub k)
  have hr_sq (k : Fin (m - 1)) : (t / √(hG.eigenvalues k)) ^ 2 = (r_k k) ^ 2 + α ^ 2 := by
    have hpos := (gram_eigenvalues_pos_and_le hξ.le hU k).1
    rw [div_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt (hr_sub k).le]; ring
  let b := hG.eigenvectorBasis
  let Φ_inv : (Fin (m - 1) → ℝ) → (Fin (m - 1) → ℝ) :=
    fun d => (b.repr.symm (WithLp.toLp 2 d)).ofLp
  have hm_Φ : Measurable Φ_inv :=
    (PiLp.continuous_ofLp 2 _).measurable.comp
      (b.repr.symm.continuous.measurable.comp
        (PiLp.continuous_toLp 2 (fun _ : Fin (m - 1) => ℝ)).measurable)
  let μ_k : Fin (m - 1) → Measure ℝ := fun k =>
    volume.withDensity fun x => ENNReal.ofReal (gaussianWeight (r_k k) x / r_k k)
  have _ (k : Fin (m - 1)) : IsProbabilityMeasure (μ_k k) := by
    simpa [μ_k, Module.finrank_self] using
      ProbabilityTheory.isProbabilityMeasure_gaussianWeight (E := ℝ) (r_k k) (hr_pos k)
  let μ_Q : Measure (Fin (m - 1) → ℝ) := Measure.map Φ_inv (Measure.pi μ_k)
  refine ⟨μ_Q, (Measure.isProbabilityMeasure_map_iff hm_Φ.aemeasurable).mpr inferInstance,
    fun w' => ?_⟩
  let u : Fin (m - 1) → ℝ := (b.repr (WithLp.toLp 2 w')).ofLp
  have hmeas_int : Measurable fun δ : Fin (m - 1) → ℝ =>
      ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 (w' - δ)) / α ^ (m - 1)) :=
    ENNReal.measurable_ofReal.comp
      (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin (m - 1) => ℝ)).measurable.comp
          (measurable_const.sub measurable_id))).div_const _)
  rw [lintegral_map hmeas_int hm_Φ]
  have hnorm_iso (d : Fin (m - 1) → ℝ) :
      ‖WithLp.toLp 2 (w' - Φ_inv d)‖ ^ 2 = ∑ k : Fin (m - 1), (u k - d k) ^ 2 := by
    have hsub : WithLp.toLp 2 (w' - Φ_inv d) = b.repr.symm (WithLp.toLp 2 (u - d)) := by
      ext j; simp [u, Φ_inv]
    rw [hsub, b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => by simp [Real.norm_eq_abs, sq_abs]
  have heq_f (d : Fin (m - 1) → ℝ) :
      ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 (w' - Φ_inv d)) / α ^ (m - 1)) =
        ∏ k : Fin (m - 1), ENNReal.ofReal (gaussianWeight α (u k - d k) / α) := by
    have hprod : gaussianWeight α (WithLp.toLp 2 (w' - Φ_inv d)) / α ^ (m - 1) =
        ∏ k : Fin (m - 1), gaussianWeight α (u k - d k) / α := by
      simp only [gaussianWeight, hnorm_iso, Real.norm_eq_abs, sq_abs, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_div, ← Real.exp_sum]
    rw [hprod]
    exact ENNReal.ofReal_prod_of_nonneg fun k _ =>
      div_nonneg (ProbabilityTheory.gaussianWeight_pos _ _).le hα.le
  simp_rw [heq_f]
  rw [lintegral_pi_prod_eq_prod μ_k (fun k x => ENNReal.ofReal (gaussianWeight α (u k - x) / α))
    fun k => ENNReal.measurable_ofReal.comp
      (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
        (measurable_const.sub measurable_id)).div_const _)]
  have h1d (k : Fin (m - 1)) :
      ∫⁻ x : ℝ, ENNReal.ofReal (gaussianWeight α (u k - x) / α) ∂μ_k k =
        ENNReal.ofReal (gaussianWeight (t / √(hG.eigenvalues k)) (u k) /
          (t / √(hG.eigenvalues k))) := by
    have hlam := (gram_eigenvalues_pos_and_le hξ.le hU k).1
    have hsig : 0 < t / √(hG.eigenvalues k) := div_pos ht (Real.sqrt_pos.mpr hlam)
    dsimp only [μ_k]
    have hm1 : Measurable fun x : ℝ => ENNReal.ofReal (gaussianWeight (r_k k) x / r_k k) :=
      ENNReal.measurable_ofReal.comp
        ((ProbabilityTheory.continuous_gaussianWeight _).measurable.div_const _)
    have hm2 : Measurable fun x : ℝ => ENNReal.ofReal (gaussianWeight α (u k - x) / α) :=
      ENNReal.measurable_ofReal.comp
        (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
          (measurable_const.sub measurable_id)).div_const _)
    rw [lintegral_withDensity_eq_lintegral_mul volume hm1 hm2]
    simpa only [Pi.mul_apply, mul_comm] using
      gaussian_1d_conv_integral hα (hr_pos k) hsig (hr_sq k) (u k)
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ =>
    div_nonneg (ProbabilityTheory.gaussianWeight_pos _ _).le
      (div_nonneg ht.le (Real.sqrt_nonneg _))]
  congr 1
  simp only [Finset.prod_div_distrib, I_0]
  congr 1
  simp only [gaussianWeight, Real.norm_eq_abs, sq_abs]
  rw [← Real.exp_sum, gram_norm_sq_eq_sum_eigenvalues U' w', Finset.mul_sum, Finset.sum_div]
  dsimp only [u, b]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hlam := (gram_eigenvalues_pos_and_le hξ.le hU k).1
  rw [div_pow, Real.sq_sqrt hlam.le]; field_simp

private lemma ellipsoid_sub_riemann_sum_le {m q : ℕ} (_hm : 1 < m) [NeZero q]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (c' : Fin (m - 1) → ℝ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let U' := castRealMat (dropFirstCol U)
    ∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
        ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w')))
          ∂volume := by
  intro t U'
  have _ : IsZLattice ℝ (gridLattice (m - 1) q) := isZLattice_gridLattice (NeZero.pos q)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let hG := gram_isHermitian U'
  let I_0 := ∏ k : Fin (m - 1), t / √(hG.eigenvalues k)
  have hI0_pos : 0 < I_0 := Finset.prod_pos fun k _ =>
    div_pos ht (Real.sqrt_pos.mpr (gram_eigenvalues_pos_and_le hξ.le hU k).1)
  obtain ⟨μ_Q, hμ_Q, hconv⟩ := ellipsoid_gaussian_conv_rep hξ hα hs_p hU
  rw [ellipsoid_gaussian_integral_eq hξ ht hU]
  have hLHS : (∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j)))) /
      ENNReal.ofReal I_0 =
      ∫⁻ δ : Fin (m - 1) → ℝ, ∑' y' : Fin (m - 1) → ℤ,
        ENNReal.ofReal (gaussianWeight α
          (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) / α ^ (m - 1)) ∂μ_Q := by
    rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    have heq (y' : Fin (m - 1) → ℤ) :
        ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) *
          (ENNReal.ofReal I_0)⁻¹ =
          ∫⁻ δ : Fin (m - 1) → ℝ,
            ENNReal.ofReal (gaussianWeight α
              (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) / α ^ (m - 1)) ∂μ_Q := by
      rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hI0_pos, hconv]
    simp_rw [heq]
    have hmeas_y' (y' : Fin (m - 1) → ℤ) : Measurable fun δ : Fin (m - 1) → ℝ =>
        ENNReal.ofReal (gaussianWeight α
          (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) / α ^ (m - 1)) :=
      ENNReal.measurable_ofReal.comp
        (((ProbabilityTheory.continuous_gaussianWeight α).measurable.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin (m - 1) => ℝ)).measurable.comp
            (measurable_const.sub measurable_id))).div_const _)
    rw [← lintegral_tsum fun y' => (hmeas_y' y').aemeasurable]
  have hmass_pt (δ : Fin (m - 1) → ℝ) :
      (∑' y' : Fin (m - 1) → ℤ,
        ENNReal.ofReal (gaussianWeight α
          (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) / α ^ (m - 1))) ≤
        ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) := by
    let eL : (Fin (m - 1) → ℤ) ≃ ↥(gridLattice (m - 1) q) :=
      { toFun := fun y' => ⟨fracVecLin q y', (ModulusSwitch.mem_gridLattice_iff _).mpr ⟨y', rfl⟩⟩
        invFun := fun v => gridCoord q v.val
        left_inv := fun y' => gridCoord_fracVecLin q y'
        right_inv := fun v => Subtype.ext (fracVecLin_gridCoord_of_mem q v.property) }
    have htsum_eq : (∑' y' : Fin (m - 1) → ℤ,
        ENNReal.ofReal (gaussianWeight α
          (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) / α ^ (m - 1))) =
        ENNReal.ofReal (ZLattice.gaussianMass (gridLattice (m - 1) q) α
          (WithLp.toLp 2 (δ - c')) / α ^ (m - 1)) := by
      have hterm (y' : Fin (m - 1) → ℤ) :
          gaussianWeight α (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) =
            gaussianWeight α ((eL y').val - WithLp.toLp 2 (δ - c')) := by
        congr 1; ext j; simp [eL, fracVecLin]; ring
      simp_rw [hterm, ZLattice.gaussianMass, ← eL.tsum_eq
        (fun w : ↥(gridLattice (m - 1) q) => gaussianWeight α (w.val - WithLp.toLp 2 (δ - c')))]
      have hsum : Summable fun y' : Fin (m - 1) → ℤ =>
          gaussianWeight α ((eL y').val - WithLp.toLp 2 (δ - c')) / α ^ (m - 1) :=
        (eL.summable_iff.mpr
          (ZLattice.summable_gaussianWeight (gridLattice (m - 1) q) α hα _)).div_const _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun y' =>
        div_nonneg (ProbabilityTheory.gaussianWeight_pos _ _).le (pow_nonneg hα.le _)) hsum,
        tsum_div_const]
    rw [htsum_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd := (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le (gridLattice (m - 1) q)
      α hα ε hε hη_α (WithLp.toLp 2 (δ - c'))).2
    rw [covolume_gridLattice_eq (m - 1) q, finrank_euclideanSpace_fin] at hbd
    have h1 := div_le_div_of_nonneg_right hbd (pow_nonneg hα.le (m - 1))
    have hpow : α ^ (m - 1) / (q : ℝ)⁻¹ ^ (m - 1) * (1 + ε) / α ^ (m - 1) =
        (1 + ε) * (q : ℝ) ^ (m - 1) := by
      rw [inv_pow, inv_eq_one_div]
      field_simp [hα.ne', Nat.cast_ne_zero.mpr (NeZero.ne q)]
    exact h1.trans_eq hpow
  have hdiv_le : (∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j)))) /
      ENNReal.ofReal I_0 ≤ ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) := by
    rw [hLHS]
    calc ∫⁻ δ : Fin (m - 1) → ℝ, _ ∂μ_Q
        ≤ ∫⁻ _ : Fin (m - 1) → ℝ, ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) ∂μ_Q :=
          lintegral_mono hmass_pt
      _ = ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) := by simp
  exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hI0_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hdiv_le

private lemma ellipsoid_riemann_sum_le_one {q : ℕ}
    {ξ α s_p ε : ℝ} (hε : 0 < ε)
    (U : Matrix (Fin 1) (Fin 1) ℤ) (m_0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let col0 : Fin 1 → ℝ := fun i => (U i 0 : ℝ)
    let U' := castRealMat (dropFirstCol U)
    ∑' y' : Fin 0 → ℤ,
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit 1 (m_0, y')))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (1 - 1)) *
        ∫⁻ w' : Fin 0 → ℝ,
          ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
  intro t col0 U'
  have h0 : (∑' y' : Fin 0 → ℤ,
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit 1 (m_0, y'))))) =
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0))) := by
    rw [tsum_eq_single (0 : Fin 0 → ℤ) fun y' hy' => False.elim (hy' (Subsingleton.elim y' 0))]
    congr 1
    have hvec : fracVecLin q (U *ᵥ finProdTailSplit 1 (m_0, 0)) =
        WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0) := by
      ext i; have hi : i = 0 := Fin.ext (by omega); subst hi
      simp [fracVecLin, Matrix.mulVec, dotProduct, col0, finProdTailSplit]; ring
    rw [hvec]
  have hI : (∫⁻ w' : Fin 0 → ℝ, ENNReal.ofReal (gaussianWeight t
      (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume) =
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0))) := by
    have heq : (fun w' : Fin 0 → ℝ => ENNReal.ofReal (gaussianWeight t
        (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w')))) =
        fun _ => ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0))) := by
      ext w'; congr 3; ext i; simp
    rw [heq, lintegral_const]
    have hvol1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
    rw [hvol1, mul_one]
  rw [h0, hI]
  simp only [Nat.sub_self, pow_zero, mul_one]
  exact le_mul_of_one_le_left zero_le (by simpa using (by linarith : (1 : ℝ) ≤ 1 + ε))

lemma ellipsoid_riemann_sum_le {m q : ℕ} [NeZero m] [NeZero q]
    {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_α : 1 < m → ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU : IsQualityBasis z ξ U) (m_0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
    let U' := castRealMat (dropFirstCol U)
    ∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
        ∫⁻ w' : Fin (m - 1) → ℝ,
          ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
  by_cases hm1 : m = 1
  · subst hm1; exact ellipsoid_riemann_sum_le_one hε U m_0
  · intro t col0 U'
    have hm_gt : 1 < m := lt_of_le_of_ne (NeZero.pos m) (Ne.symm hm1)
    let T : EuclideanSpace ℝ (Fin (m - 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      { toFun := fun v => WithLp.toLp 2 (U' *ᵥ v.ofLp)
        map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun r x => by ext i; simp [Matrix.mulVec_smul] }
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.range T
    let v0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0)
    let v_par : K := K.orthogonalProjectionOnto v0
    obtain ⟨c_euc, hc_eq⟩ := v_par.property
    let c' : Fin (m - 1) → ℝ := c_euc.ofLp
    let v_perp : EuclideanSpace ℝ (Fin m) := v0 - v_par.val
    have hv_perp_orth : ∀ w : EuclideanSpace ℝ (Fin m), w ∈ K → inner ℝ w v_perp = 0 := fun w hw =>
      (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal v0) w hw
    have hsplit (w' : Fin (m - 1) → ℝ) :
        gaussianWeight t (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w')) =
          gaussianWeight t v_perp * gaussianWeight t (WithLp.toLp 2 (U' *ᵥ (w' + c'))) := by
      have hadd : T (WithLp.toLp 2 (w' + c')) = WithLp.toLp 2 (U' *ᵥ w') + v_par.val := by
        have hTc : T (WithLp.toLp 2 c') = v_par.val := by simpa [T, c'] using hc_eq
        rw [← hTc, WithLp.toLp_add, map_add]; ext i; simp [T]
      have hv_eq : WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w') =
          v_perp + T (WithLp.toLp 2 (w' + c')) := by
        rw [hadd]; ext i; simp [v_perp, v0]
      rw [hv_eq]
      have horth : inner ℝ v_perp (T (WithLp.toLp 2 (w' + c'))) = 0 := by
        rw [real_inner_comm]; exact hv_perp_orth _ (LinearMap.mem_range.mpr ⟨_, rfl⟩)
      have hnsq : ‖v_perp + T (WithLp.toLp 2 (w' + c'))‖ ^ 2 =
          ‖v_perp‖ ^ 2 + ‖WithLp.toLp 2 (U' *ᵥ (w' + c'))‖ ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero]; rfl
      simp only [gaussianWeight, hnsq, mul_add, add_div, Real.exp_add]
    have hvec (y' : Fin (m - 1) → ℤ) :
        fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')) =
          WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ fun j => (y' j : ℝ) / q) := by
      ext i
      change (q : ℝ)⁻¹ * ((∑ j : Fin m, U i j * finProdTailSplit m (m_0, y') j : ℤ) : ℝ) =
        ((m_0 / (q : ℝ)) • col0 + U' *ᵥ fun j => (y' j : ℝ) / q) i
      have hsum_int : (∑ j : Fin m, U i j * finProdTailSplit m (m_0, y') j) =
          U i ⟨0, NeZero.pos m⟩ * m_0 +
            ∑ k : Fin (m - 1), U i ⟨k.val + 1, by omega⟩ * y' k :=
        sum_mul_finProdTailSplit m (fun j => U i j) m_0 y'
      rw [hsum_int]; push_cast
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col0, U', castRealMat, Matrix.mulVec,
        dotProduct, Matrix.map_apply, dropFirstCol, ← div_eq_inv_mul, add_div, Finset.sum_div]
      congr 1; · ring
      · refine Finset.sum_congr rfl fun k _ => by ring
    have htsum_eq : (∑' y' : Fin (m - 1) → ℤ,
        ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y'))))) =
        ENNReal.ofReal (gaussianWeight t v_perp) *
          ∑' y' : Fin (m - 1) → ℤ,
            ENNReal.ofReal (gaussianWeight t
              (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) := by
      have ht1 (y' : Fin (m - 1) → ℤ) :
          ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')))) =
            ENNReal.ofReal (gaussianWeight t v_perp) *
              ENNReal.ofReal (gaussianWeight t
                (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) := by
        rw [hvec y', hsplit (fun j => (y' j : ℝ) / q),
          ENNReal.ofReal_mul (ProbabilityTheory.gaussianWeight_pos _ _).le]
        rfl
      simp_rw [ht1]
      exact ENNReal.tsum_mul_left
    have hint_eq : (∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
        (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume) =
        ENNReal.ofReal (gaussianWeight t v_perp) *
          ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w')))
            ∂volume := by
      have ht2 (w' : Fin (m - 1) → ℝ) :
          ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w'))) =
            ENNReal.ofReal (gaussianWeight t v_perp) *
              ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ (w' + c')))) := by
        rw [hsplit w', ENNReal.ofReal_mul (ProbabilityTheory.gaussianWeight_pos _ _).le]
      simp_rw [ht2]
      have hmeas_w : Measurable fun w' : Fin (m - 1) → ℝ =>
          ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ (w' + c')))) :=
        ENNReal.measurable_ofReal.comp
          ((ProbabilityTheory.continuous_gaussianWeight t).measurable.comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
              ((continuous_mulVec_const U').measurable.comp (measurable_id.add_const c'))))
      rw [lintegral_const_mul _ hmeas_w]
      congr 1
      exact (measurePreserving_add_right (volume : Measure (Fin (m - 1) → ℝ)) c').lintegral_comp
        (ENNReal.measurable_ofReal.comp
          ((ProbabilityTheory.continuous_gaussianWeight t).measurable.comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable.comp
              (continuous_mulVec_const U').measurable)))
    rw [htsum_eq, hint_eq]
    calc ENNReal.ofReal (gaussianWeight t v_perp) * _
        ≤ ENNReal.ofReal (gaussianWeight t v_perp) *
            (ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) * _) :=
          mul_le_mul_of_nonneg_left
            (ellipsoid_sub_riemann_sum_le hm_gt hξ hα hs_p hε (hη_α hm_gt) hU c') zero_le
      _ = ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
            (ENNReal.ofReal (gaussianWeight t v_perp) * _) := by ring

private lemma torus_tiling_1d (g : ℝ → ENNReal) (hg : Measurable g) (a : ℝ) :
    ∫⁻ u : ℝ in Set.Ioc (0 : ℝ) 1, (∑' k : ℤ, g ((k : ℝ) + a - u)) ∂volume =
      ∫⁻ w : ℝ, g w ∂volume := by
  have hk_meas (k : ℤ) : Measurable (fun u : ℝ => g ((k : ℝ) + a - u)) :=
    hg.comp (measurable_const.sub measurable_id)
  rw [lintegral_tsum fun k => (hk_meas k).aemeasurable]
  let S : ℤ → Set ℝ := fun k => Set.Ico ((k : ℝ) + a - 1) ((k : ℝ) + a)
  have hk_term (k : ℤ) :
      ∫⁻ u : ℝ in Set.Ioc (0 : ℝ) 1, g ((k : ℝ) + a - u) ∂volume =
        ∫⁻ w : ℝ in S k, g w ∂volume := by
    let e := MeasurableEquiv.subLeft ((k : ℝ) + a)
    have hmp : MeasurePreserving e volume volume :=
      Measure.measurePreserving_sub_left volume ((k : ℝ) + a)
    have hpre : e ⁻¹' S k = Set.Ioc (0 : ℝ) 1 := by
      ext u; change (k : ℝ) + a - u ∈ S k ↔ u ∈ Set.Ioc (0 : ℝ) 1
      simp only [S, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding g (S k)
  simp_rw [hk_term]
  have hmS : ∀ k : ℤ, MeasurableSet (S k) := fun k => measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hw1.2, hw2.1]
    · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hw1.1, hw2.2]
  have huniv : (⋃ k : ℤ, S k) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌊w - a⌋ + 1, ?_, ?_⟩ <;> push_cast
    · linarith [Int.floor_le (w - a)]
    · linarith [Int.lt_floor_add_one (w - a)]
  rw [← lintegral_iUnion hmS hdisj, huniv, Measure.restrict_univ]

lemma torus_tiling_pi :
    ∀ {d : ℕ} (G : (Fin d → ℝ) → ENNReal), Measurable G → ∀ (a : Fin d → ℝ),
      ∫⁻ u : Fin d → ℝ, (∑' k : Fin d → ℤ, G (fun j => (k j : ℝ) + a j - u j))
          ∂(Measure.pi fun _ => volume.restrict (Set.Ioc (0 : ℝ) 1)) =
        ∫⁻ w : Fin d → ℝ, G w ∂volume
  | 0, G, _, a => by
    have hts (u : Fin 0 → ℝ) :
        (∑' k : Fin 0 → ℤ, G fun j => (k j : ℝ) + a j - u j) = G fun j => Fin.elim0 j := by
      rw [tsum_eq_single (0 : Fin 0 → ℤ) fun k hk => False.elim (hk (Subsingleton.elim k 0))]
      congr 1; ext j; exact Fin.elim0 j
    simp_rw [hts]
    have hconst : (fun _ : Fin 0 → ℝ => G (fun j => Fin.elim0 j)) = G := by
      ext u; congr 1; ext j; exact Fin.elim0 j
    have hpi1 : (Measure.pi fun _ : Fin 0 => volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ = 1 := by
      simp
    have hvol1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
    rw [lintegral_const, hpi1, mul_one, ← hconst, lintegral_const, hvol1, mul_one]
  | d + 1, G, hG, a => by
    let μ_ioc : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have _ : IsProbabilityMeasure μ_ioc := isProbabilityMeasure_restrict_Ioc_zero_one
    let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let eZ := Fin.insertNthEquiv (fun _ : Fin (d + 1) => ℤ) 0
    have hmp_ioc := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => μ_ioc) 0).symm
    have hmp_vol :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0).symm
    let F : (Fin (d + 1) → ℝ) → ENNReal :=
      fun u => ∑' k : Fin (d + 1) → ℤ, G fun j => (k j : ℝ) + a j - u j
    have hF : Measurable F := Measurable.tsum fun k =>
      hG.comp (measurable_pi_iff.mpr fun j => measurable_const.sub (measurable_pi_apply j))
    have heq_f (p : ℝ × (Fin d → ℝ)) :
        F (eR.symm p) = ∑' k0 : ℤ, ∑' k' : Fin d → ℤ,
          G (eR.symm ((k0 : ℝ) + a 0 - p.fst, fun j => (k' j : ℝ) + a j.succ - p.snd j)) := by
      dsimp only [F]
      rw [← eZ.tsum_eq, tsum_prod' (f := fun q => G fun j => (eZ q j : ℝ) + a j - eR.symm p j)]
      refine tsum_congr fun k0 => tsum_congr fun k' => ?_
      congr 1; ext j; refine Fin.cases ?_ (fun j' => ?_) j
      · simp [eR, eZ, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [eR, eZ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.cons_succ]
    have hmeas_G' : Measurable (Function.uncurry fun w0 (w' : Fin d → ℝ) => G (eR.symm (w0, w'))) :=
      hG.comp eR.symm.measurable
    dsimp only [eR] at heq_f
    change ∫⁻ u, F u ∂Measure.pi (fun _ => μ_ioc) = _
    rw [← hmp_ioc.lintegral_comp hF]
    simp_rw [heq_f]
    have hmeas_in : Measurable fun p : ℝ × (Fin d → ℝ) => ∑' k0 : ℤ, ∑' k' : Fin d → ℤ,
        G (eR.symm ((k0 : ℝ) + a 0 - p.fst, fun j => (k' j : ℝ) + a j.succ - p.snd j)) :=
      Measurable.tsum fun k0 => Measurable.tsum fun k' => hG.comp (eR.symm.measurable.comp
        (Measurable.prodMk (measurable_const.sub measurable_fst)
          (measurable_pi_iff.mpr fun j => measurable_const.sub
            ((measurable_pi_apply j).comp measurable_snd))))
    rw [lintegral_prod _ hmeas_in.aemeasurable]
    have hswap (u0 : ℝ) :
        (∫⁻ u' : Fin d → ℝ, ∑' k0 : ℤ, ∑' k' : Fin d → ℤ,
          G (eR.symm ((k0 : ℝ) + a 0 - u0, fun j => (k' j : ℝ) + a j.succ - u' j))
          ∂Measure.pi fun _ => μ_ioc) =
          ∑' k0 : ℤ, ∫⁻ w' : Fin d → ℝ, G (eR.symm ((k0 : ℝ) + a 0 - u0, w')) ∂volume := by
      have hk0_m (k0 : ℤ) : Measurable fun u' : Fin d → ℝ => ∑' k' : Fin d → ℤ,
          G (eR.symm ((k0 : ℝ) + a 0 - u0, fun j => (k' j : ℝ) + a j.succ - u' j)) :=
        Measurable.tsum fun k' => hG.comp (eR.symm.measurable.comp
          (Measurable.prodMk measurable_const
            (measurable_pi_iff.mpr fun j => measurable_const.sub (measurable_pi_apply j))))
      rw [lintegral_tsum fun k0 => (hk0_m k0).aemeasurable]
      refine tsum_congr fun k0 => ?_
      exact torus_tiling_pi (fun w' => G (eR.symm ((k0 : ℝ) + a 0 - u0, w')))
        (hG.comp (eR.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (fun j => a j.succ)
    have h_sum_eq (u0 : ℝ) :
        (∑' k0 : ℤ, ∫⁻ w' : Fin d → ℝ, G (eR.symm ((k0 : ℝ) + a 0 - u0, w')) ∂volume) =
          ∫⁻ w' : Fin d → ℝ, ∑' k0 : ℤ, G (eR.symm ((k0 : ℝ) + a 0 - u0, w')) ∂volume :=
      (lintegral_tsum fun k0 => (hG.comp (eR.symm.measurable.comp
        (measurable_const.prodMk measurable_id))).aemeasurable).symm
    simp_rw [hswap, h_sum_eq]
    have hmeas_w0 : Measurable fun q : ℝ × (Fin d → ℝ) =>
        ∑' k0 : ℤ, G (eR.symm ((k0 : ℝ) + a 0 - q.fst, q.snd)) :=
      Measurable.tsum fun k0 => hG.comp (eR.symm.measurable.comp
        (Measurable.prodMk (measurable_const.sub measurable_fst) measurable_snd))
    rw [← lintegral_prod _ hmeas_w0.aemeasurable, lintegral_prod_symm _ hmeas_w0.aemeasurable]
    have hw0_eq (w' : Fin d → ℝ) :
        (∫⁻ u0 : ℝ, ∑' k0 : ℤ, G (eR.symm ((k0 : ℝ) + a 0 - u0, w')) ∂μ_ioc) =
          ∫⁻ w0 : ℝ, G (eR.symm (w0, w')) ∂volume :=
      torus_tiling_1d (fun w0 => G (eR.symm (w0, w')))
        (hG.comp (eR.symm.measurable.comp (measurable_id.prodMk measurable_const))) (a 0)
    simp_rw [hw0_eq]
    let G_pair : ℝ × (Fin d → ℝ) → ENNReal := fun p => G (eR.symm p)
    have hm_Gp : Measurable G_pair := hG.comp eR.symm.measurable
    change ∫⁻ y : Fin d → ℝ, ∫⁻ w0 : ℝ, G_pair (w0, y) ∂volume ∂volume = _
    rw [← MeasureTheory.lintegral_prod_symm G_pair hm_Gp.aemeasurable]
    conv_lhs => arg 1; arg 2; rw [MeasureTheory.volume_pi]
    change ∫⁻ p : ℝ × (Fin d → ℝ), G (eR.symm p)
        ∂((volume : Measure ℝ).prod (Measure.pi fun _ => volume)) = _
    rw [hmp_vol.lintegral_comp hG, ← MeasureTheory.volume_pi]

end

end Cslib.Crypto.LWE.ExtendedLWE
