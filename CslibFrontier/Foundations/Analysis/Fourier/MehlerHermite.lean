/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.MehlerPoly

import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Mehler Kernel Operator and Beckner's Theorem 2

This module completes Beckner's Theorem 2 ([Beckner1975], eqs. `[7]`–`[8]`, p. 638) by extending
the polynomial Mehler contraction `eLpNorm_mehlerOp_poly_le` from `MehlerPoly` via dense
polynomial approximation to `mehlerCLM : L^p(stdGaussian) →L[ℂ] L^q(stdGaussian)` (`1 < p ≤ 2`)
and identifying it with `mehlerOp (I * √(p - 1))` on `L^2(stdGaussian)` for `1 < p < 2`.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.dense_polyToLpLM`: polynomials are dense in
  `L^p(stdGaussian)` for `1 ≤ p ≤ 2`.
* `Cslib.ForMathlib.Analysis.Fourier.mehlerCLM`, `norm_mehlerCLM_le`, and
  `eLpNorm_mehlerCLM_le`: the contraction `L^p(stdGaussian) →L[ℂ] L^q(stdGaussian)` extending
  `mehlerOp (I * √(p - 1))` from polynomials.
* `Cslib.ForMathlib.Analysis.Fourier.mehlerCLM_eq_mehlerOp_of_memLp_two` and
  `eLpNorm_mehlerOp_le`: on `L^2 ∩ L^p` the extension agrees with the Mehler integral, giving
  Beckner's Theorem 2 for the pointwise operator.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Theorem 2,
  eqs. `[7]`–`[8]`, pp. 638–641.
-/

public section

namespace Cslib.ForMathlib.Analysis.Fourier

open MeasureTheory Complex Real ProbabilityTheory Filter
open scoped ENNReal Finset NNReal Polynomial Topology

section MehlerExtension

private noncomputable def toPoly1 : MvPolynomial (Fin 1) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private lemma eval_toPoly1 (q : MvPolynomial (Fin 1) ℝ) (y : ℝ) :
    (toPoly1 q).eval y = MvPolynomial.eval (fun _ => y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [toPoly1]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, MvPolynomial.eval_X, hp]
    simp [toPoly1]

private noncomputable def ofRealPoly (q : ℝ[X]) : ℂ[X] :=
  q.map Complex.ofRealHom

@[simp]
private lemma eval_ofRealPoly (q : ℝ[X]) (y : ℝ) :
    (ofRealPoly q).eval (y : ℂ) = ((q.eval y : ℝ) : ℂ) := by
  simp [ofRealPoly, Polynomial.eval_eq_sum_range]

/-- Linear embedding of complex polynomials into `L^p(stdGaussian)` for `1 ≤ p`. -/
noncomputable def polyToLpLM (p : ℝ) (hp1 : 1 ≤ p) :
    ℂ[X] →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) stdGaussian where
  toFun P := (memLp_poly_stdGaussian P (by positivity)).toLp (fun y : ℝ => P.eval (y : ℂ))
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(memLp_poly_stdGaussian (P + Q) (by positivity)).coeFn_toLp,
      Lp.coeFn_add ((memLp_poly_stdGaussian P (by positivity)).toLp (fun y : ℝ => P.eval (y : ℂ)))
        ((memLp_poly_stdGaussian Q (by positivity)).toLp (fun y : ℝ => Q.eval (y : ℂ))),
      (memLp_poly_stdGaussian P (by positivity)).coeFn_toLp,
      (memLp_poly_stdGaussian Q (by positivity)).coeFn_toLp] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply, h1, h3, h4]
    simp
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [(memLp_poly_stdGaussian (c • P) (by positivity)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_poly_stdGaussian P (by positivity)).toLp
        (fun y : ℝ => P.eval (y : ℂ))),
      (memLp_poly_stdGaussian P (by positivity)).coeFn_toLp] with x h1 h2 h3
    dsimp only [RingHom.id_apply]
    rw [h2, Pi.smul_apply, smul_eq_mul, h1, h3]
    simp

theorem coeFn_polyToLpLM {p : ℝ} (hp1 : 1 ≤ p) (P : ℂ[X]) :
    (polyToLpLM p hp1 P : ℝ → ℂ) =ᵐ[stdGaussian] fun y : ℝ => P.eval (y : ℂ) :=
  (memLp_poly_stdGaussian P (by positivity)).coeFn_toLp

private lemma dense_real_poly_two (f : ℝ → ℝ) (hf : MemLp f 2 stdGaussian) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : ℝ[X], eLpNorm (f - fun x : ℝ => P.eval x) 2 stdGaussian < ENNReal.ofReal ε := by
  let e₁ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hmp : MeasurePreserving e₁
      (Measure.pi fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal 0 1) :=
    measurePreserving_piUnique (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1)
  have hf_pi : MemLp (f ∘ e₁) 2 (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    hf.comp_measurePreserving (by simpa [stdGaussian_eq] using hmp)
  obtain ⟨q, hq⟩ := ProbabilityTheory.exists_eLpNorm_sub_eval_lt_pi_gaussianReal hf_pi
    (ENNReal.ofReal_pos.2 hε)
  refine ⟨toPoly1 q, ?_⟩
  have hcomp :
      ((f - fun x : ℝ => (toPoly1 q).eval x) ∘ e₁) =
        (f ∘ e₁) - fun z : Fin 1 → ℝ => MvPolynomial.eval z q := by
    ext z
    simp only [Pi.sub_apply, Function.comp_apply]
    have hz : (fun _ : Fin 1 => e₁ z) = z := funext fun i => by
      have hi : i = default := Fin.eq_zero i
      simp [e₁, hi]
    rw [eval_toPoly1, hz]
  have hae : AEStronglyMeasurable (f - fun x : ℝ => (toPoly1 q).eval x) stdGaussian :=
    hf.aestronglyMeasurable.sub (toPoly1 q).continuous.aestronglyMeasurable
  rw [stdGaussian_eq, ← eLpNorm_comp_measurePreserving (by simpa [stdGaussian_eq] using hae) hmp,
    hcomp]
  exact hq

private lemma eLpNorm_poly_sub_simpleFunc_lt {p : ℝ} (_hp1 : 1 ≤ p)
    (s : Lp.simpleFunc ℂ (ENNReal.ofReal p) stdGaussian) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X],
      eLpNorm ((s : ℝ → ℂ) - fun z : ℝ => P.eval (z : ℂ)) 2 stdGaussian < ENNReal.ofReal ε := by
  let s' := Lp.simpleFunc.toSimpleFunc s
  let Cnn : ℝ≥0 := s'.range.sup (fun z : ℂ => ‖z‖₊)
  let C : ℝ := Cnn
  have hC : ∀ x : ℝ, ‖s' x‖ ≤ C := fun x =>
    NNReal.coe_le_coe.2 (Finset.le_sup (f := fun z : ℂ => ‖z‖₊) (SimpleFunc.mem_range_self s' x))
  have hre_m : Measurable (fun x : ℝ => (s' x).re) :=
    Complex.continuous_re.measurable.comp s'.measurable
  have him_m : Measurable (fun x : ℝ => (s' x).im) :=
    Complex.continuous_im.measurable.comp s'.measurable
  have h_re : MemLp (fun x : ℝ => (s' x).re) 2 stdGaussian :=
    MemLp.of_bound hre_m.aestronglyMeasurable C
      (Eventually.of_forall fun x => (Complex.abs_re_le_norm (s' x)).trans (hC x))
  have h_im : MemLp (fun x : ℝ => (s' x).im) 2 stdGaussian :=
    MemLp.of_bound him_m.aestronglyMeasurable C
      (Eventually.of_forall fun x => (Complex.abs_im_le_norm (s' x)).trans (hC x))
  obtain ⟨q_re, hq_re⟩ := dense_real_poly_two _ h_re (half_pos hε)
  obtain ⟨q_im, hq_im⟩ := dense_real_poly_two _ h_im (half_pos hε)
  let P : ℂ[X] := ofRealPoly q_re + Polynomial.C I * ofRealPoly q_im
  refine ⟨P, ?_⟩
  have hs' : ((s : Lp ℂ (ENNReal.ofReal p) stdGaussian) : ℝ → ℂ) =ᵐ[stdGaussian] s' :=
    (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
  have hcongr :
      eLpNorm ((s : ℝ → ℂ) - fun z : ℝ => P.eval (z : ℂ)) 2 stdGaussian =
        eLpNorm (fun z : ℝ => s' z - P.eval (z : ℂ)) 2 stdGaussian :=
    eLpNorm_congr_ae (hs'.mono fun z hz => by simp [hz])
  have hsplit : (fun z : ℝ => s' z - P.eval (z : ℂ)) =
      (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) +
        (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) := by
    ext z
    apply Complex.ext <;> simp [P]
  rw [hcongr, hsplit]
  have hre_meas : AEStronglyMeasurable
      (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) stdGaussian :=
    (Complex.continuous_ofReal.measurable.comp
      (hre_m.sub q_re.continuous.measurable)).aestronglyMeasurable
  have him_meas : AEStronglyMeasurable
      (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) stdGaussian :=
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (him_m.sub q_im.continuous.measurable)))).aestronglyMeasurable
  have hre_c :
      eLpNorm (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) 2 stdGaussian <
        ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt (eLpNorm_mono hre_meas fun z => ?_) hq_re
    rw [Complex.norm_real]
    rfl
  have him_c :
      eLpNorm (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) 2 stdGaussian <
        ENNReal.ofReal (ε / 2) := by
    refine lt_of_le_of_lt (eLpNorm_mono him_meas fun z => ?_) hq_im
    rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rfl
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt ?_
  calc
    eLpNorm (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) 2 stdGaussian +
        eLpNorm (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) 2 stdGaussian
      < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hre_c him_c
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Metric form of `dense_polyToLpLM`: every `f ∈ L^p(γ)` with `1 ≤ p ≤ 2` is `ε`-close to the
image of a polynomial. -/
theorem exists_polyToLpLM_dist_lt {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : Lp ℂ (ENNReal.ofReal p) stdGaussian)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℂ[X], ‖f - polyToLpLM p hp1 P‖ < ε := by
  have h_sf : DenseRange (Subtype.val :
      Lp.simpleFunc ℂ (ENNReal.ofReal p) stdGaussian → Lp ℂ (ENNReal.ofReal p) stdGaussian) :=
    Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.1 h_sf f (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := eLpNorm_poly_sub_simpleFunc_lt hp1 s (half_pos hε)
  refine ⟨P, ?_⟩
  have hsp_norm :
      ‖(s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - polyToLpLM p hp1 P‖ < ε / 2 := by
    rw [Lp.norm_def]
    have hae :
        ⇑((s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - polyToLpLM p hp1 P) =ᵐ[stdGaussian]
          ⇑(s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - fun z : ℝ => P.eval (z : ℂ) := by
      filter_upwards [Lp.coeFn_sub (s : Lp ℂ (ENNReal.ofReal p) stdGaussian) (polyToLpLM p hp1 P),
        coeFn_polyToLpLM hp1 P] with z hz1 hz2
      rw [hz1, Pi.sub_apply, Pi.sub_apply, hz2]
    have hle :
        eLpNorm ⇑((s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - polyToLpLM p hp1 P)
            (ENNReal.ofReal p) stdGaussian ≤
          eLpNorm (⇑(s : Lp ℂ (ENNReal.ofReal p) stdGaussian) - fun z : ℝ => P.eval (z : ℂ))
            2 stdGaussian := by
      rw [eLpNorm_congr_ae hae]
      exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp2)
    exact (ENNReal.toReal_lt_toReal
      (hle.trans_lt (hP.trans_le le_top)).ne ENNReal.ofReal_ne_top).2 (hle.trans_lt hP) |>.trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  calc
    ‖f - polyToLpLM p hp1 P‖ = dist f (polyToLpLM p hp1 P) := (dist_eq_norm _ _).symm
    _ ≤ dist f (s : Lp ℂ (ENNReal.ofReal p) stdGaussian) +
          dist (s : Lp ℂ (ENNReal.ofReal p) stdGaussian) (polyToLpLM p hp1 P) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hs (by simpa [dist_eq_norm] using hsp_norm)
    _ = ε := add_halves ε

/-- Complex polynomials are dense in `L^p(stdGaussian)` for `1 ≤ p ≤ 2`. -/
theorem dense_polyToLpLM {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange (polyToLpLM p hp1) :=
  Metric.denseRange_iff.2 fun f ε hε => by
    simpa [dist_eq_norm] using exists_polyToLpLM_dist_lt hp1 hp2 f ε hε

/-- The complex Mehler operator at `ω = i √(p - 1)` maps every polynomial into `L^q(γ)` for
all `0 < q`, since it maps polynomials to polynomials. -/
theorem memLp_mehlerOp_poly (p : ℝ) {q : ℝ} (hq : 0 < q) (P : ℂ[X]) :
    MemLp (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
      (ENNReal.ofReal q) stdGaussian := by
  obtain ⟨c, hc⟩ := exists_hermite_coeff P
  set d := P.natDegree
  set ω := I * (√(p - 1) : ℂ)
  set Q_herm : ℂ[X] := ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (ω ^ m * c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  have hP : (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ =>
      (∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ) := by
    ext y; simp [Polynomial.eval_finsetSum, hc]
  have hQ : mehlerOp ω (fun y : ℝ => P.eval (y : ℂ)) = fun x : ℝ => Q_herm.eval (x : ℂ) := by
    ext x; rw [hP]; exact mehlerOp_hermite_sum (√(p - 1)) x d c
  rw [hQ]
  exact memLp_poly_stdGaussian Q_herm hq

private noncomputable def mehlerPolyLp {p q : ℝ}
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    Lp ℂ (ENNReal.ofReal q) stdGaussian :=
  (memLp_mehlerOp_poly p hpq.symm.pos P).toLp _

private noncomputable def mehlerPolyToLpLM {p q : ℝ}
    (hpq : Real.HolderConjugate p q) :
    ℂ[X] →ₗ[ℂ] Lp ℂ (ENNReal.ofReal q) stdGaussian where
  toFun := mehlerPolyLp hpq
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(memLp_mehlerOp_poly p hpq.symm.pos (P + Q)).coeFn_toLp,
      Lp.coeFn_add (mehlerPolyLp hpq P) (mehlerPolyLp hpq Q),
      (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp,
      (memLp_mehlerOp_poly p hpq.symm.pos Q).coeFn_toLp] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply]
    dsimp only [mehlerPolyLp]
    rw [h1, h3, h4]
    simpa using mehlerOp_add_poly (√(p - 1)) x P Q
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [(memLp_mehlerOp_poly p hpq.symm.pos (c • P)).coeFn_toLp,
      Lp.coeFn_smul c (mehlerPolyLp hpq P),
      (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp] with x h1 h2 h3
    dsimp only [RingHom.id_apply]
    rw [h2, Pi.smul_apply, smul_eq_mul]
    dsimp only [mehlerPolyLp]
    rw [h1, h3]
    exact mehlerOp_smul_poly (√(p - 1)) x c P

/-- Continuous extension of the Mehler operator `mehlerOp (I * √(p - 1))` from polynomials to
`L^p(stdGaussian) →L[ℂ] L^q(stdGaussian)` for `1 < p ≤ 2` and Hölder conjugate `q`. -/
noncomputable def mehlerCLM {p q : ℝ} (_hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) stdGaussian →L[ℂ] Lp ℂ (ENNReal.ofReal q) stdGaussian :=
  (mehlerPolyToLpLM hpq).extendOfNorm (polyToLpLM p hpq.lt.le)

private lemma mehlerPolyToLpLM_norm_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    ‖mehlerPolyToLpLM hpq P‖ ≤ 1 * ‖polyToLpLM p hpq.lt.le P‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  have hL :
      eLpNorm ((mehlerPolyToLpLM hpq P : Lp ℂ (ENNReal.ofReal q) stdGaussian) : ℝ → ℂ)
          (ENNReal.ofReal q) stdGaussian =
        eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
          (ENNReal.ofReal q) stdGaussian :=
    eLpNorm_congr_ae (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp
  have hR :
      eLpNorm ((polyToLpLM p hpq.lt.le P : Lp ℂ (ENNReal.ofReal p) stdGaussian) : ℝ → ℂ)
          (ENNReal.ofReal p) stdGaussian =
        eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian :=
    eLpNorm_congr_ae (coeFn_polyToLpLM hpq.lt.le P)
  rw [hL, hR]
  have hlt : eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) stdGaussian ≠ ∞ :=
    (memLp_poly_stdGaussian P hpq.pos).eLpNorm_lt_top.ne
  exact ENNReal.toReal_mono hlt (eLpNorm_mehlerOp_poly_le hp2 hpq P)

/-- **Beckner's Theorem 2 (operator norm bound)** ([Beckner1975], eqs. `[7]`–`[8]`):
`‖mehlerCLM‖ ≤ 1` from `L^p(stdGaussian)` to `L^q(stdGaussian)` for `1 < p ≤ 2`. -/
theorem norm_mehlerCLM_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖mehlerCLM hp2 hpq‖ ≤ 1 :=
  (mehlerPolyToLpLM hpq).opNorm_extendOfNorm_le (dense_polyToLpLM hpq.lt.le hp2) zero_le_one
    (mehlerPolyToLpLM_norm_le hp2 hpq)

/-- `mehlerCLM` agrees a.e. with `mehlerOp (I * √(p - 1))` on complex polynomials. -/
theorem mehlerCLM_poly {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (P : ℂ[X]) :
    (mehlerCLM hp2 hpq (polyToLpLM p hpq.lt.le P) : ℝ → ℂ) =ᵐ[stdGaussian]
      mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) := by
  have heq : mehlerCLM hp2 hpq (polyToLpLM p hpq.lt.le P) = mehlerPolyToLpLM hpq P :=
    (mehlerPolyToLpLM hpq).extendOfNorm_eq (dense_polyToLpLM hpq.lt.le hp2)
      ⟨1, mehlerPolyToLpLM_norm_le hp2 hpq⟩ P
  rw [heq]
  exact (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp

/-- `eLpNorm` form of `norm_mehlerCLM_le` on `Lp ℂ (ENNReal.ofReal p) stdGaussian`. -/
theorem eLpNorm_mehlerCLM_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) stdGaussian) :
    eLpNorm (mehlerCLM hp2 hpq f : ℝ → ℂ) (ENNReal.ofReal q) stdGaussian ≤
      eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) stdGaussian := by
  have hnorm : ‖mehlerCLM hp2 hpq f‖ ≤ ‖f‖ :=
    (mehlerCLM hp2 hpq).le_opNorm f |>.trans (mul_le_of_le_one_left (norm_nonneg f)
      (norm_mehlerCLM_le hp2 hpq))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top _).ne).1 hnorm

private lemma norm_mehlerKernel_I_mul {p : ℝ} (hp1 : 1 < p) (x y : ℝ) :
    ‖mehlerKernel (I * ↑(√(p - 1))) x y‖ =
      p ^ (-(1 / 2 : ℝ)) * Real.exp ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hsub : 0 ≤ p - 1 := by linarith
  have hsq : (√(p - 1) : ℂ) ^ 2 = ((p - 1 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt hsub
  have hω2 : (I * (√(p - 1) : ℂ)) ^ 2 = -((p - 1 : ℝ) : ℂ) := by
    calc (I * (√(p - 1) : ℂ)) ^ 2 = I ^ 2 * (√(p - 1) : ℂ) ^ 2 := by ring
    _ = -1 * ((p - 1 : ℝ) : ℂ) := by rw [I_sq, hsq]
    _ = -((p - 1 : ℝ) : ℂ) := by ring
  have h1ω2 : 1 - (I * (√(p - 1) : ℂ)) ^ 2 = (p : ℂ) := by rw [hω2]; push_cast; ring
  have hpow : (1 - (I * (√(p - 1) : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) =
      ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [h1ω2, show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hp0.le]
  have hexp_re :
      (-((I * ((√(p - 1) : ℝ) : ℂ)) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
            2 * (I * ((√(p - 1) : ℝ) : ℂ)) * (x : ℂ) * (y : ℂ)) /
          (2 * (1 - (I * ((√(p - 1) : ℝ) : ℂ)) ^ 2))).re =
        (p - 1) * (x ^ 2 + y ^ 2) / (2 * p) := by
    have hnum :
        (-(-((p - 1 : ℝ) : ℂ) * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
              2 * (I * ((√(p - 1) : ℝ) : ℂ)) * (x : ℂ) * (y : ℂ)) / (2 * (p : ℂ))) =
          ((((p - 1) * (x ^ 2 + y ^ 2) / (2 * p) : ℝ) : ℂ) +
            (((√(p - 1) * x * y / p : ℝ) : ℂ) * I)) := by
      push_cast
      have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0.ne'
      field_simp [hp_ne]
      ring
    rw [h1ω2, hω2, hnum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    ring
  rw [mehlerKernel_apply, Complex.norm_mul, hpow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp, hexp_re]

private lemma memLp_mehlerKernel_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (x : ℝ) :
    MemLp (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian := by
  have hmeas : Measurable (mehlerKernel (I * ↑(√(p - 1))) x) := by
    have hfun : mehlerKernel (I * ↑(√(p - 1))) x = fun y : ℝ =>
        (1 - (I * ↑(√(p - 1))) ^ 2) ^ (-(1 / 2 : ℂ)) *
          cexp (-((I * ↑(√(p - 1))) ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) -
            2 * (I * ↑(√(p - 1))) * x * y) / (2 * (1 - (I * ↑(√(p - 1))) ^ 2))) :=
      funext fun y => mehlerKernel_apply _ x y
    rw [hfun]
    fun_prop
  have hgauss_meas : Measurable (fun y : ℝ =>
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 y)) := by
    simp only [ProbabilityTheory.gaussianPDFReal_def]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable,
    stdGaussian_eq, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ProbabilityTheory.gaussianPDF_def,
    integrable_withDensity_iff_integrable_smul' hgauss_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hp0 : 0 < p := by linarith
  have hb : 0 < (2 - p) / (2 * p) := div_pos (by linarith) (by positivity)
  have hfun : (fun y : ℝ =>
      (ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 y)).toReal •
        ‖mehlerKernel (I * ↑(√(p - 1))) x y‖ ^ 2) =
      fun y : ℝ => ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2 *
        Real.exp ((p - 1) / p * x ^ 2)) * Real.exp (-((2 - p) / (2 * p)) * y ^ 2) := by
    ext y
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y),
      ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [norm_mehlerKernel_I_mul hp1 x y, smul_eq_mul, NNReal.coe_one, sub_zero, mul_pow,
      ← Real.exp_natCast_mul]
    have hp_ne : p ≠ 0 := hp0.ne'
    have hexp : -(y ^ 2) / (2 * 1) + ↑2 * ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p)) =
        (p - 1) / p * x ^ 2 + -((2 - p) / (2 * p)) * y ^ 2 := by
      field_simp; ring
    calc
      (√(2 * Real.pi * 1))⁻¹ * Real.exp (-(y ^ 2) / (2 * 1)) *
          ((p ^ (-(1 / 2 : ℝ))) ^ 2 * Real.exp (↑2 * ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p))))
        = ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2) *
            (Real.exp (-(y ^ 2) / (2 * 1)) *
              Real.exp (↑2 * ((p - 1) * (x ^ 2 + y ^ 2) / (2 * p)))) := by ring
      _ = ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2) *
            (Real.exp ((p - 1) / p * x ^ 2) * Real.exp (-((2 - p) / (2 * p)) * y ^ 2)) := by
          rw [← Real.exp_add, hexp, ← Real.exp_add]
      _ = ((√(2 * Real.pi * 1))⁻¹ * (p ^ (-(1 / 2 : ℝ))) ^ 2 * Real.exp ((p - 1) / p * x ^ 2)) *
            Real.exp (-((2 - p) / (2 * p)) * y ^ 2) := by ring
  rw [hfun]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma norm_mehlerOp_sub_le {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (x : ℝ)
    {f g : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) (hg : MemLp g 2 stdGaussian) :
    ‖mehlerOp (I * ↑(√(p - 1))) f x - mehlerOp (I * ↑(√(p - 1))) g x‖ ≤
      (eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian).toReal *
        (eLpNorm (f - g) 2 stdGaussian).toReal := by
  have hk := memLp_mehlerKernel_two hp1 hp2 x
  have h1 : Integrable (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * f y) stdGaussian :=
    hk.integrable_mul hf
  have h2 : Integrable (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * g y) stdGaussian :=
    hk.integrable_mul hg
  rw [mehlerOp_apply, mehlerOp_apply, ← integral_sub h1 h2]
  have hsub : (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * f y -
      mehlerKernel (I * ↑(√(p - 1))) x y * g y) =
      fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y := by
    ext y; simp [mul_sub]
  rw [hsub]
  have heLp_1 :
      eLpNorm (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y) 1 stdGaussian =
        ENNReal.ofReal (∫ y, ‖mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y‖ ∂stdGaussian) := by
    have hmem : MemLp (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y) 1 stdGaussian :=
      memLp_one_iff_integrable.2 (hk.integrable_mul (hf.sub hg))
    simpa using hmem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
  have hholder := eLpNorm_smul_le_mul_eLpNorm (p := (2 : ℝ≥0∞)) (q := 2) (r := 1)
    hk.aestronglyMeasurable (hf.sub hg).aestronglyMeasurable
  change eLpNorm (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (f - g) y) 1 stdGaussian ≤
    _ at hholder
  have hmul_ne : eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian *
      eLpNorm (f - g) 2 stdGaussian ≠ ∞ :=
    ENNReal.mul_ne_top hk.eLpNorm_lt_top.ne (hf.sub hg).eLpNorm_lt_top.ne
  have htoReal := ENNReal.toReal_mono hmul_ne (heLp_1 ▸ hholder)
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), ENNReal.toReal_mul] at htoReal
  exact (norm_integral_le_integral_norm _).trans htoReal

private lemma tendsto_mehlerOp_poly_of_memLp_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) (P : ℕ → ℂ[X])
    (hP : Tendsto (fun n => ‖(hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp f -
      polyToLpLM 2 (by norm_num) (P n)‖) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P n).eval (y : ℂ)) x)
      atTop (𝓝 (mehlerOp (I * ↑(√(p - 1))) f x)) := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let f₂ : Lp ℂ (ENNReal.ofReal 2) stdGaussian :=
    (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hK_const : Tendsto (fun n =>
      (eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian).toReal *
        ‖f₂ - polyToLpLM 2 (by norm_num) (P n)‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_const
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
  have hPn2 : MemLp (fun y : ℝ => (P n).eval (y : ℂ)) 2 stdGaussian := by
    simpa using memLp_poly_stdGaussian (P n) (r := 2) (by norm_num)
  have hsub := norm_mehlerOp_sub_le hp1 hp2 x hPn2 hf
  have hae2 : ((fun y : ℝ => (P n).eval (y : ℂ)) - f) =ᵐ[stdGaussian]
      -⇑(f₂ - polyToLpLM 2 (by norm_num) (P n)) := by
    filter_upwards [Lp.coeFn_sub f₂ (polyToLpLM 2 (by norm_num) (P n)),
      MemLp.coeFn_toLp (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)),
      coeFn_polyToLpLM (p := 2) (by norm_num) (P n)] with y h1 h2 h3
    rw [Pi.neg_apply, h1, Pi.sub_apply, Pi.sub_apply, h2, h3, neg_sub]
  have hsub' :
      ‖mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P n).eval (y : ℂ)) x -
          mehlerOp (I * ↑(√(p - 1))) f x‖ ≤
        (eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 stdGaussian).toReal *
          (eLpNorm ((fun y : ℝ => (P n).eval (y : ℂ)) - f)
            (ENNReal.ofReal 2) stdGaussian).toReal := by
    simpa only [ENNReal.ofReal_ofNat] using hsub
  rw [Lp.norm_def, ← eLpNorm_neg ⇑(f₂ - polyToLpLM 2 (by norm_num) (P n)),
    ← eLpNorm_congr_ae hae2]
  exact hsub'

/-- On `MemLp f 2 stdGaussian` with `1 < p < 2`, `mehlerCLM` agrees a.e. with `mehlerOp`. -/
theorem mehlerCLM_eq_mehlerOp_of_memLp_two {p q : ℝ} (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {f : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) :
    (mehlerCLM hp2.le hpq
        ((hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)).toLp f) : ℝ → ℂ)
      =ᵐ[stdGaussian] mehlerOp (I * ↑(√(p - 1))) f := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let f₂ : Lp ℂ (ENNReal.ofReal 2) stdGaussian :=
    (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)).toLp f
  let hfp_mem : MemLp f (ENNReal.ofReal p) stdGaussian :=
    hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)
  let fp : Lp ℂ (ENNReal.ofReal p) stdGaussian := hfp_mem.toLp f
  have hchoose : ∀ n : ℕ, ∃ P : ℂ[X], ‖f₂ - polyToLpLM 2 (by norm_num) P‖ < 1 / (n + 1 : ℝ) :=
    fun n => exists_polyToLpLM_dist_lt (by norm_num) le_rfl f₂ (1 / (n + 1 : ℝ)) (by positivity)
  choose P hP using hchoose
  have ht2 : Tendsto (fun n => ‖f₂ - polyToLpLM 2 (by norm_num) (P n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => (hP n).le)
  have ht_fp : Tendsto (fun n => fp - polyToLpLM p hpq.lt.le (P n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
    rw [Lp.norm_def, Lp.norm_def]
    have hae_p : ⇑(fp - polyToLpLM p hpq.lt.le (P n)) =ᵐ[stdGaussian]
        ⇑(f₂ - polyToLpLM 2 (by norm_num) (P n)) := by
      filter_upwards [Lp.coeFn_sub fp (polyToLpLM p hpq.lt.le (P n)),
        Lp.coeFn_sub f₂ (polyToLpLM 2 (by norm_num) (P n)),
        MemLp.coeFn_toLp hfp_mem,
        MemLp.coeFn_toLp (hf.mono_exponent (by norm_num : ENNReal.ofReal 2 ≤ 2)),
        coeFn_polyToLpLM hpq.lt.le (P n), coeFn_polyToLpLM (p := 2) (by norm_num) (P n)]
        with y h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5, h6]
    have hle := (eLpNorm_congr_ae hae_p).le.trans
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2.le))
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne hle
  have ht_T : Tendsto (fun n =>
      eLpNorm ((mehlerCLM hp2.le hpq (polyToLpLM p hpq.lt.le (P n)) : ℝ → ℂ) -
        (mehlerCLM hp2.le hpq fp : ℝ → ℂ)) (ENNReal.ofReal q) stdGaussian) atTop (𝓝 0) := by
    have ht_diff := ((mehlerCLM hp2.le hpq).continuous.tendsto _).comp
      (by simpa using (tendsto_const_nhds (x := fp)).sub ht_fp)
    have hnorm0 : Tendsto (fun n => ‖mehlerCLM hp2.le hpq (polyToLpLM p hpq.lt.le (P n)) -
        mehlerCLM hp2.le hpq fp‖) atTop (𝓝 0) := by
      simpa [sub_self] using (ht_diff.sub_const (mehlerCLM hp2.le hpq fp)).norm
    have hEq : (fun n => eLpNorm ((mehlerCLM hp2.le hpq (polyToLpLM p hpq.lt.le (P n)) : ℝ → ℂ) -
        (mehlerCLM hp2.le hpq fp : ℝ → ℂ)) (ENNReal.ofReal q) stdGaussian) =
        fun n => ENNReal.ofReal ‖mehlerCLM hp2.le hpq (polyToLpLM p hpq.lt.le (P n)) -
          mehlerCLM hp2.le hpq fp‖ := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
    rw [hEq, ← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
  obtain ⟨ns, hns, h_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.2 (by linarith [hpq.symm.lt])).ne' ht_T).exists_seq_tendsto_ae
  have h_poly : ∀ᵐ x ∂stdGaussian, ∀ n : ℕ,
      (mehlerCLM hp2.le hpq (polyToLpLM p hpq.lt.le (P n)) : ℝ → ℂ) x =
        mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P n).eval (y : ℂ)) x :=
    ae_all_iff.2 fun n => mehlerCLM_poly hp2.le hpq (P n)
  filter_upwards [h_ae, h_poly] with x hx_ae hx_poly
  have h_sub_pt := (tendsto_mehlerOp_poly_of_memLp_two hpq.lt hp2 hf P ht2 x).comp hns.tendsto_atTop
  have h_eq_seq : (fun i => (mehlerCLM hp2.le hpq (polyToLpLM p hpq.lt.le (P (ns i))) : ℝ → ℂ) x) =
      fun i => mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P (ns i)).eval (y : ℂ)) x :=
    funext fun i => hx_poly (ns i)
  rw [h_eq_seq] at hx_ae
  exact tendsto_nhds_unique hx_ae h_sub_pt

/-- **Beckner's Theorem 2** ([Beckner1975], eqs. `[7]`–`[8]`): for `1 < p < 2` with Hölder
conjugate `q`, the Mehler operator `mehlerOp (I * √(p - 1))` maps `L^2(stdGaussian)` into
`L^q(stdGaussian)` with `‖mehlerOp (I * √(p - 1)) f‖_{L^q(γ)} ≤ ‖f‖_{L^p(γ)}`. -/
theorem eLpNorm_mehlerOp_le {p q : ℝ} (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q) {f : ℝ → ℂ} (hf : MemLp f 2 stdGaussian) :
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) f) (ENNReal.ofReal q) stdGaussian ≤
      eLpNorm f (ENNReal.ofReal p) stdGaussian := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  have hp_mem : MemLp f (ENNReal.ofReal p) stdGaussian :=
    hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)
  have h_eq := mehlerCLM_eq_mehlerOp_of_memLp_two hp2 hpq hf
  calc
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) f) (ENNReal.ofReal q) stdGaussian
      = eLpNorm (mehlerCLM hp2.le hpq (hp_mem.toLp f) : ℝ → ℂ)
          (ENNReal.ofReal q) stdGaussian :=
        eLpNorm_congr_ae h_eq.symm
    _ ≤ eLpNorm (hp_mem.toLp f : ℝ → ℂ) (ENNReal.ofReal p) stdGaussian :=
        eLpNorm_mehlerCLM_le hp2.le hpq (hp_mem.toLp f)
    _ = eLpNorm f (ENNReal.ofReal p) stdGaussian := eLpNorm_congr_ae hp_mem.coeFn_toLp

end MehlerExtension

end Cslib.ForMathlib.Analysis.Fourier

end
