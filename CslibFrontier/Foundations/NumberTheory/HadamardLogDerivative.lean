/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import CslibFrontier.Foundations.Analysis.Complex.WeierstrassFactor
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.Analysis.Complex.HadamardFactorization
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Hadamard Logarithmic-Derivative Bridges and Orbit Cancellation for `ζ`

This module formalizes the genus-one Weierstrass primary factor, symmetric four-zero orbit
pairing around `s = 1 / 2`, and the unconditional Hadamard logarithmic-derivative expansion of the
Riemann zeta function with constant-term cancellation `Re B = -∑_ρ Re(1 / ρ)` ([Kadiri2005],
§1 eq. (1) on p. 3 and §3 eqs. after (16) on p. 13; see also [Hadamard1893], Part III §§34–38).

The elementary genus-one factor and centered orbit-block helpers adapt ideas from
[IEANTN/HadamardLogDerivative](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/IEANTN/HadamardLogDerivative.lean)
in `AlexKontorovich/PrimeNumberTheoremAnd` (Apache-2.0).

## Main declarations

* `Cslib.ForMathlib.NumberTheory.hadamardGenusOneFactor`: genus-one primary factor
  `(1 - z / a) * exp (z / a)`, with paired cancellation `(1 - (z / a) ^ 2)`.
* `Cslib.ForMathlib.NumberTheory.centeredHadamardOrbitBlock`: four-element centered orbit block
  `(1 - ((s - 1 / 2) / (ρ - 1 / 2)) ^ 2) * (1 - ((s - 1 / 2) / (star ρ - 1 / 2)) ^ 2)` and its
  finite product `finiteCenteredHadamardOrbitProduct`.
* `Cslib.ForMathlib.NumberTheory.re_inv_orbit_nonneg_of_abs_im_ge` and
  `Cslib.ForMathlib.NumberTheory.re_inv_orbit_nonneg_of_re_mem`: positivity of the real part of
  four-zero orbit sums
  `1 / (s - α) + 1 / (s - star α) + 1 / (s - (1 - α)) + 1 / (s - (1 - star α))`.
* `Cslib.ForMathlib.NumberTheory.re_completedRiemannZeta₀_zero_eq_tsum`: unconditional identity
  `(completedRiemannZeta₀ 0).re = ∑' ρ, (1 / ρ).re` over nontrivial zeros of `ζ` (equivalent to
  Kadiri's `Re B = -∑ Re(1 / ρ)` on p. 13).
* `Cslib.ForMathlib.NumberTheory.neg_re_logDeriv_riemannZeta_eq_kadiri`: Kadiri (2005) eq. (1)
  expressing `Re(-ζ'(s)/ζ(s))` without the Hadamard constant `B`, and its positivity inequality on
  `1 < s.re`.
-/

public section

open scoped Complex Real
open Complex Filter Topology Cslib.ForMathlib.Complex

namespace Cslib.ForMathlib.NumberTheory

/-! ## Genus-one primary factors and centered orbit blocks -/

/-- The genus-one Hadamard primary factor `(1 - z / a) * Complex.exp (z / a)`. -/
noncomputable def hadamardGenusOneFactor (a z : ℂ) : ℂ :=
  weierstrassFactor 1 (z / a)

/-- Defining equation for `hadamardGenusOneFactor` in terms of `weierstrassFactor 1`. -/
theorem hadamardGenusOneFactor_def (a z : ℂ) :
    hadamardGenusOneFactor a z = weierstrassFactor 1 (z / a) := by
  unfold hadamardGenusOneFactor
  rfl

/-- Explicit exponential expansion of `hadamardGenusOneFactor`. -/
theorem hadamardGenusOneFactor_eq (a z : ℂ) :
    hadamardGenusOneFactor a z = (1 - z / a) * Complex.exp (z / a) := by
  rw [hadamardGenusOneFactor_def, weierstrassFactor_def, partialLogSum_one]

/-- For nonzero `a`, `hadamardGenusOneFactor a z = 0 ↔ z = a`. -/
theorem hadamardGenusOneFactor_eq_zero_iff {a z : ℂ} (ha : a ≠ 0) :
    hadamardGenusOneFactor a z = 0 ↔ z = a := by
  rw [hadamardGenusOneFactor_def, weierstrassFactor_div_eq_zero_iff 1 ha]

/-- `hadamardGenusOneFactor a` is entire for every `a : ℂ`. -/
theorem differentiable_hadamardGenusOneFactor (a : ℂ) :
    Differentiable ℂ (hadamardGenusOneFactor a) := by
  intro z
  have hfun : hadamardGenusOneFactor a = fun w => weierstrassFactor 1 (w / a) :=
    funext (hadamardGenusOneFactor_def a)
  rw [hfun]
  exact (differentiable_weierstrassFactor 1 (z / a)).comp z (differentiableAt_id.div_const a)

/-- Logarithmic derivative of `hadamardGenusOneFactor a` away from `z = a`. -/
theorem logDeriv_hadamardGenusOneFactor {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (hadamardGenusOneFactor a) z = 1 / (z - a) + 1 / a := by
  have hfun : hadamardGenusOneFactor a = fun w => weierstrassFactor 1 (w / a) :=
    funext (hadamardGenusOneFactor_def a)
  rw [hfun]
  exact logDeriv_weierstrassFactor_one_div ha hz

/-- Pairing opposite roots `a` and `-a` cancels the genus-one exponential factors. -/
theorem hadamardGenusOneFactor_pair_cancellation (a z : ℂ) :
    hadamardGenusOneFactor a z * hadamardGenusOneFactor (-a) z = 1 - (z / a) ^ 2 := by
  rw [hadamardGenusOneFactor_eq, hadamardGenusOneFactor_eq]
  have hexp : Complex.exp (z / a) * Complex.exp (z / -a) = 1 := by
    rw [← Complex.exp_add, div_neg, add_neg_cancel, Complex.exp_zero]
  calc
    (1 - z / a) * Complex.exp (z / a) * ((1 - z / -a) * Complex.exp (z / -a))
        = (1 - z / a) * (1 + z / a) * (Complex.exp (z / a) * Complex.exp (z / -a)) := by
          rw [div_neg, sub_neg_eq_add]; ring
    _ = 1 - (z / a) ^ 2 := by rw [hexp, mul_one]; ring

/-- The four-element centered Hadamard orbit block associated with `ρ` around `s = 1 / 2`,
pairing `{ρ, 1 - ρ, star ρ, 1 - star ρ}`. -/
noncomputable def centeredHadamardOrbitBlock (ρ s : ℂ) : ℂ :=
  (1 - ((s - 1 / 2) / (ρ - 1 / 2)) ^ 2) *
    (1 - ((s - 1 / 2) / (star ρ - 1 / 2)) ^ 2)

/-- Defining equation for `centeredHadamardOrbitBlock`. -/
theorem centeredHadamardOrbitBlock_def (ρ s : ℂ) :
    centeredHadamardOrbitBlock ρ s =
      (1 - ((s - 1 / 2) / (ρ - 1 / 2)) ^ 2) *
        (1 - ((s - 1 / 2) / (star ρ - 1 / 2)) ^ 2) := by
  unfold centeredHadamardOrbitBlock
  rfl

/-- On the critical line `ρ.re = 1 / 2`, the two paired factors coincide. -/
theorem centeredHadamardOrbitBlock_criticalLine {ρ s : ℂ} (hre : ρ.re = 1 / 2) :
    centeredHadamardOrbitBlock ρ s = (1 - ((s - 1 / 2) / (ρ - 1 / 2)) ^ 2) ^ 2 := by
  have hstar : star ρ - 1 / 2 = -(ρ - 1 / 2) := by
    apply Complex.ext
    · simp [hre]
    · simp
  rw [centeredHadamardOrbitBlock_def, hstar, div_neg, neg_sq, ← sq]

/-- `centeredHadamardOrbitBlock ρ` is entire for every `ρ : ℂ`. -/
theorem differentiable_centeredHadamardOrbitBlock (ρ : ℂ) :
    Differentiable ℂ (centeredHadamardOrbitBlock ρ) := by
  have hfun : centeredHadamardOrbitBlock ρ = fun s =>
      (1 - ((s - 1 / 2) / (ρ - 1 / 2)) ^ 2) *
        (1 - ((s - 1 / 2) / (star ρ - 1 / 2)) ^ 2) :=
    funext (centeredHadamardOrbitBlock_def ρ)
  rw [hfun]
  fun_prop

/-- Vanishing characterization of `centeredHadamardOrbitBlock ρ s` when `ρ ≠ 1 / 2`. -/
theorem centeredHadamardOrbitBlock_eq_zero_iff {ρ s : ℂ} (hρ : ρ ≠ 1 / 2) :
    centeredHadamardOrbitBlock ρ s = 0 ↔
      s = ρ ∨ s = 1 - ρ ∨ s = star ρ ∨ s = 1 - star ρ := by
  have hρ₀ : ρ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hρ
  have hsρ₀ : star ρ - 1 / 2 ≠ 0 := by
    intro h
    apply hρ
    have h' := congrArg star h
    simpa [sub_eq_zero] using h'
  have hfac (w : ℂ) (hw : w - 1 / 2 ≠ 0) :
      1 - ((s - 1 / 2) / (w - 1 / 2)) ^ 2 = 0 ↔ s = w ∨ s = 1 - w := by
    rw [sub_eq_zero, eq_comm, sq_eq_one_iff, div_eq_iff hw, div_eq_iff hw, one_mul, neg_one_mul]
    constructor
    · rintro (h | h)
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by ring)
  rw [centeredHadamardOrbitBlock_def, mul_eq_zero, hfac ρ hρ₀, hfac (star ρ) hsρ₀, or_assoc]

private theorem logDeriv_one_sub_sq_div {w s : ℂ} (hw : w ≠ 1 / 2) (h1 : s ≠ w)
    (h2 : s ≠ 1 - w) :
    logDeriv (fun z : ℂ => 1 - ((z - 1 / 2) / (w - 1 / 2)) ^ 2) s =
      1 / (s - w) + 1 / (s - (1 - w)) := by
  set d : ℂ := w - 1 / 2
  have hd₀ : d ≠ 0 := sub_ne_zero.mpr hw
  have hlin : HasDerivAt (fun z : ℂ => (z - 1 / 2) / d) (1 / d) s := by
    simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).div_const d
  have hsq : HasDerivAt (fun z : ℂ => 1 - ((z - 1 / 2) / d) ^ 2)
      (-((2 : ℂ) * ((s - 1 / 2) / d) * (1 / d))) s := by
    have hpow := (hlin.fun_pow 2).const_sub 1
    simpa using hpow
  have hnum_eq : 1 - ((s - 1 / 2) / d) ^ 2 = (d ^ 2 - (s - 1 / 2) ^ 2) / d ^ 2 := by
    field_simp [hd₀]
  have hfact : d ^ 2 - (s - 1 / 2) ^ 2 = -((s - w) * (s - (1 - w))) := by
    dsimp [d]
    ring
  have hsw : s - w ≠ 0 := sub_ne_zero.mpr h1
  have hs1w : s - (1 - w) ≠ 0 := sub_ne_zero.mpr h2
  rw [logDeriv_apply, hsq.deriv, hnum_eq, hfact]
  field_simp [hd₀, hsw, hs1w]
  ring

/-- Logarithmic derivative of `centeredHadamardOrbitBlock ρ` away from its four roots. -/
theorem logDeriv_centeredHadamardOrbitBlock {ρ s : ℂ} (hρ : ρ ≠ 1 / 2)
    (h1 : s ≠ ρ) (h2 : s ≠ 1 - ρ) (h3 : s ≠ star ρ) (h4 : s ≠ 1 - star ρ) :
    logDeriv (centeredHadamardOrbitBlock ρ) s =
      (1 / (s - ρ) + 1 / (s - (1 - ρ))) + (1 / (s - star ρ) + 1 / (s - (1 - star ρ))) := by
  have hsρ₀ : star ρ ≠ 1 / 2 := fun h => by
    apply hρ
    simpa using congrArg star h
  let f₁ : ℂ → ℂ := fun z => 1 - ((z - 1 / 2) / (ρ - 1 / 2)) ^ 2
  let f₂ : ℂ → ℂ := fun z => 1 - ((z - 1 / 2) / (star ρ - 1 / 2)) ^ 2
  have hfac : ∀ {w : ℂ}, w ≠ 1 / 2 → s ≠ w → s ≠ 1 - w →
      (1 - ((s - 1 / 2) / (w - 1 / 2)) ^ 2) ≠ 0 := by
    intro w hw hsw hs1w hzero
    rw [sub_eq_zero, eq_comm, sq_eq_one_iff, div_eq_iff (sub_ne_zero.mpr hw),
      div_eq_iff (sub_ne_zero.mpr hw), one_mul, neg_one_mul] at hzero
    rcases hzero with h' | h'
    · exact hsw (by linear_combination h')
    · exact hs1w (by linear_combination h')
  have hfac₁ : f₁ s ≠ 0 := hfac hρ h1 h2
  have hfac₂ : f₂ s ≠ 0 := hfac hsρ₀ h3 h4
  have hd₁ : DifferentiableAt ℂ f₁ s := by dsimp [f₁]; fun_prop
  have hd₂ : DifferentiableAt ℂ f₂ s := by dsimp [f₂]; fun_prop
  have hfun : centeredHadamardOrbitBlock ρ = fun z => f₁ z * f₂ z :=
    funext (centeredHadamardOrbitBlock_def ρ)
  rw [hfun, logDeriv_fun_mul s hfac₁ hfac₂ hd₁ hd₂,
    logDeriv_one_sub_sq_div hρ h1 h2, logDeriv_one_sub_sq_div hsρ₀ h3 h4]

/-- Finite product of centered Hadamard orbit blocks. -/
noncomputable def finiteCenteredHadamardOrbitProduct {ι : Type*} (S : Finset ι)
    (ρ : ι → ℂ) (s : ℂ) : ℂ :=
  ∏ i ∈ S, centeredHadamardOrbitBlock (ρ i) s

/-- Defining equation for `finiteCenteredHadamardOrbitProduct`. -/
theorem finiteCenteredHadamardOrbitProduct_def {ι : Type*} (S : Finset ι)
    (ρ : ι → ℂ) (s : ℂ) :
    finiteCenteredHadamardOrbitProduct S ρ s = ∏ i ∈ S, centeredHadamardOrbitBlock (ρ i) s := by
  unfold finiteCenteredHadamardOrbitProduct
  rfl

/-- `finiteCenteredHadamardOrbitProduct S ρ` is entire. -/
theorem differentiable_finiteCenteredHadamardOrbitProduct {ι : Type*}
    (S : Finset ι) (ρ : ι → ℂ) :
    Differentiable ℂ (finiteCenteredHadamardOrbitProduct S ρ) := by
  classical
  have hdiff_prod : ∀ T : Finset ι,
      Differentiable ℂ (fun z => ∏ i ∈ T, centeredHadamardOrbitBlock (ρ i) z) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [differentiable_const]
    | insert a s ha ih =>
        have hmul : (fun z => ∏ i ∈ insert a s, centeredHadamardOrbitBlock (ρ i) z) =
            fun z => centeredHadamardOrbitBlock (ρ a) z *
              ∏ i ∈ s, centeredHadamardOrbitBlock (ρ i) z := by
          ext z
          rw [Finset.prod_insert ha]
        rw [hmul]
        exact (differentiable_centeredHadamardOrbitBlock (ρ a)).mul ih
  have hfun : finiteCenteredHadamardOrbitProduct S ρ =
      fun z => ∏ i ∈ S, centeredHadamardOrbitBlock (ρ i) z :=
    funext (finiteCenteredHadamardOrbitProduct_def S ρ)
  rw [hfun]
  exact hdiff_prod S

/-- Logarithmic derivative of `finiteCenteredHadamardOrbitProduct S ρ` away from orbit roots. -/
theorem logDeriv_finiteCenteredHadamardOrbitProduct {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {s : ℂ} (hs : ∀ i ∈ S, ρ i ≠ 1 / 2 ∧ s ≠ ρ i ∧ s ≠ 1 - ρ i ∧ s ≠ star (ρ i) ∧
      s ≠ 1 - star (ρ i)) :
    logDeriv (finiteCenteredHadamardOrbitProduct S ρ) s =
      ∑ i ∈ S, ((1 / (s - ρ i) + 1 / (s - (1 - ρ i))) +
        (1 / (s - star (ρ i)) + 1 / (s - (1 - star (ρ i))))) := by
  have hne : ∀ i ∈ S, centeredHadamardOrbitBlock (ρ i) s ≠ 0 := by
    intro i hi
    rcases hs i hi with ⟨hρ, h1, h2, h3, h4⟩
    intro hzero
    rcases (centeredHadamardOrbitBlock_eq_zero_iff hρ).mp hzero with rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact h4 rfl
  have hdiff : ∀ i ∈ S, DifferentiableAt ℂ (centeredHadamardOrbitBlock (ρ i)) s :=
    fun i _ => (differentiable_centeredHadamardOrbitBlock (ρ i)).differentiableAt
  have hfun : finiteCenteredHadamardOrbitProduct S ρ =
      fun z => ∏ i ∈ S, centeredHadamardOrbitBlock (ρ i) z :=
    funext (finiteCenteredHadamardOrbitProduct_def S ρ)
  rw [hfun, logDeriv_fun_prod hne hdiff]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases hs i hi with ⟨hρ, h1, h2, h3, h4⟩
  exact logDeriv_centeredHadamardOrbitBlock hρ h1 h2 h3 h4

/-! ## Four-element orbit positivity and real-part identities -/

/-- Exact formula for `Re (1 / (s - α))`. -/
theorem re_inv_sub_eq (s α : ℂ) :
    (1 / (s - α)).re = (s.re - α.re) / ((s.re - α.re) ^ 2 + (s.im - α.im) ^ 2) := by
  have hns : Complex.normSq (s - α) = (s.re - α.re) ^ 2 + (s.im - α.im) ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [one_div, Complex.inv_re, Complex.sub_re, hns]

/-- `0 ≤ Re (1 / (s - α))` whenever `α.re ≤ s.re`. -/
theorem re_inv_sub_nonneg_of_re_le {s α : ℂ} (hre : α.re ≤ s.re) :
    0 ≤ (1 / (s - α)).re := by
  rw [re_inv_sub_eq]
  exact div_nonneg (sub_nonneg.mpr hre) (by positivity)

/-- `0 < Re (1 / (s - α))` whenever `α.re < s.re`. -/
theorem re_inv_sub_pos_of_re_lt {s α : ℂ} (hre : α.re < s.re) :
    0 < (1 / (s - α)).re := by
  rw [re_inv_sub_eq]
  have hnum : 0 < s.re - α.re := sub_pos.mpr hre
  exact div_pos hnum (add_pos_of_pos_of_nonneg (sq_pos_of_pos hnum) (sq_nonneg _))

/-- Exact real-part identity pairing `α` and `1 - star α` (which share imaginary part `α.im`)
away from the poles `s = α` and `s = 1 - star α`. -/
theorem re_inv_sub_add_one_sub_star_eq {s α : ℂ} (hs1 : s ≠ α) (hs2 : s ≠ 1 - star α) :
    (1 / (s - α) + 1 / (s - (1 - star α))).re =
      ((2 * s.re - 1) * ((s.re - α.re) * (s.re + α.re - 1) + (s.im - α.im) ^ 2)) /
        (((s.re - α.re) ^ 2 + (s.im - α.im) ^ 2) *
          ((s.re + α.re - 1) ^ 2 + (s.im - α.im) ^ 2)) := by
  have hre₂ : (s - (1 - star α)).re = s.re + α.re - 1 := by simp; ring
  have him₂ : (s - (1 - star α)).im = s.im - α.im := by simp
  have h1 : (1 / (s - α)).re = (s.re - α.re) / ((s.re - α.re) ^ 2 + (s.im - α.im) ^ 2) :=
    re_inv_sub_eq s α
  have h2 : (1 / (s - (1 - star α))).re =
      (s.re + α.re - 1) / ((s.re + α.re - 1) ^ 2 + (s.im - α.im) ^ 2) := by
    rw [re_inv_sub_eq]
    have hns : s.re - (1 - star α).re = s.re + α.re - 1 := by simp; ring
    have hni : s.im - (1 - star α).im = s.im - α.im := by simp
    rw [hns, hni]
  have ha : (s.re - α.re) ^ 2 + (s.im - α.im) ^ 2 ≠ 0 := by
    have hns : Complex.normSq (s - α) = (s.re - α.re) ^ 2 + (s.im - α.im) ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [← hns]
    exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr hs1)).ne'
  have hb : (s.re + α.re - 1) ^ 2 + (s.im - α.im) ^ 2 ≠ 0 := by
    have hns : Complex.normSq (s - (1 - star α)) =
        (s.re + α.re - 1) ^ 2 + (s.im - α.im) ^ 2 := by
      simp [Complex.normSq_apply, sq]
      ring
    rw [← hns]
    exact (Complex.normSq_pos.mpr (sub_ne_zero.mpr hs2)).ne'
  rw [Complex.add_re, h1, h2]
  field_simp [ha, hb]
  ring

/-- Positivity of `Re (1 / (s - α) + 1 / (s - (1 - star α)))` for `1 / 2 ≤ s.re`,
`α.re ∈ [0, 1]`, and `1 / 2 ≤ |s.im - α.im|` (Kadiri's vertical-gap cancellation lemma). -/
theorem re_inv_sub_add_one_sub_star_nonneg_of_abs_im_ge {s α : ℂ} (hσ : 1 / 2 ≤ s.re)
    (hβ₀ : 0 ≤ α.re) (hβ₁ : α.re ≤ 1) (hγ : 1 / 2 ≤ |s.im - α.im|) :
    0 ≤ (1 / (s - α) + 1 / (s - (1 - star α))).re := by
  have him : s.im ≠ α.im := fun h => by
    rw [h, sub_self, abs_zero] at hγ
    linarith
  have hs1 : s ≠ α := fun h => him (congrArg Complex.im h)
  have hs2 : s ≠ 1 - star α := fun h => him (by simpa using congrArg Complex.im h)
  rw [re_inv_sub_add_one_sub_star_eq hs1 hs2]
  have h1 : 0 ≤ 2 * s.re - 1 := by linarith
  have hsq : 1 / 4 ≤ (s.im - α.im) ^ 2 := by
    nlinarith [sq_abs (s.im - α.im)]
  have hprod : -(1 / 4 : ℝ) ≤ (s.re - α.re) * (s.re + α.re - 1) := by
    have hid : (s.re - α.re) * (s.re + α.re - 1) = (s.re - 1 / 2) ^ 2 - (α.re - 1 / 2) ^ 2 := by
      ring
    rw [hid]
    have hα : (α.re - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg (s.re - 1 / 2)]
  have h2 : 0 ≤ (s.re - α.re) * (s.re + α.re - 1) + (s.im - α.im) ^ 2 := by linarith
  exact div_nonneg (mul_nonneg h1 h2) (by positivity)

/-- Positivity of the four-element orbit sum `1/(s - α) + 1/(s - star α) + 1/(s - (1 - α)) +
1/(s - (1 - star α))` for `1 / 2 ≤ s.re`, `α.re ∈ [0, 1]`, and `1 / 2 ≤ |s.im ± α.im|`. -/
theorem re_inv_orbit_nonneg_of_abs_im_ge {s α : ℂ} (hσ : 1 / 2 ≤ s.re) (hβ₀ : 0 ≤ α.re)
    (hβ₁ : α.re ≤ 1) (hγ₁ : 1 / 2 ≤ |s.im - α.im|) (hγ₂ : 1 / 2 ≤ |s.im + α.im|) :
    0 ≤ (1 / (s - α) + 1 / (s - star α) + 1 / (s - (1 - α)) + 1 / (s - (1 - star α))).re := by
  have hp₁ := re_inv_sub_add_one_sub_star_nonneg_of_abs_im_ge hσ hβ₀ hβ₁ hγ₁
  have hp₂ := re_inv_sub_add_one_sub_star_nonneg_of_abs_im_ge (s := s) (α := star α) hσ
    (by simpa using hβ₀) (by simpa using hβ₁) (by simpa [sub_neg_eq_add] using hγ₂)
  have hsum :
      (1 / (s - α) + 1 / (s - star α) + 1 / (s - (1 - α)) + 1 / (s - (1 - star α))).re =
        (1 / (s - α) + 1 / (s - (1 - star α))).re +
          (1 / (s - star α) + 1 / (s - (1 - star (star α)))).re := by
    simp [Complex.add_re]
    ring
  rw [hsum]
  exact add_nonneg hp₁ hp₂

/-- Positivity of the four-element orbit sum when `α.re ∈ [1 - s.re, s.re]` (in particular
whenever `1 ≤ s.re` and `α.re ∈ [0, 1]`). -/
theorem re_inv_orbit_nonneg_of_re_mem {s α : ℂ} (hlo : 1 - s.re ≤ α.re) (hhi : α.re ≤ s.re) :
    0 ≤ (1 / (s - α) + 1 / (s - star α) + 1 / (s - (1 - α)) + 1 / (s - (1 - star α))).re := by
  have h1 : 0 ≤ (1 / (s - α)).re := re_inv_sub_nonneg_of_re_le hhi
  have h2 : 0 ≤ (1 / (s - star α)).re := re_inv_sub_nonneg_of_re_le (by simpa using hhi)
  have h3 : 0 ≤ (1 / (s - (1 - α))).re := re_inv_sub_nonneg_of_re_le (by simp; linarith)
  have h4 : 0 ≤ (1 / (s - (1 - star α))).re :=
    re_inv_sub_nonneg_of_re_le (by simp; linarith)
  simp only [Complex.add_re]
  linarith

/-! ## Unconditional Hadamard log-derivative of `ζ` and `Re B` cancellation -/

/-- The holomorphic completion factor `π ^ (-s / 2) * Γ(s / 2 + 1) * ((s - 1) * ζ(s))`
(extended holomorphically across `s = 1` via `DirichletCharacter.LFunctionTrivChar₁ 1 s`). -/
noncomputable def completedZetaFactor (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1) *
    DirichletCharacter.LFunctionTrivChar₁ 1 s

/-- Defining equation for `completedZetaFactor`. -/
theorem completedZetaFactor_def (s : ℂ) :
    completedZetaFactor s =
      (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1) *
        DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  unfold completedZetaFactor
  rfl

private noncomputable def xiAux (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

private theorem xiAux_zero : xiAux 0 = 1 / 2 := by
  simp [xiAux]

private theorem xiAux_one : xiAux 1 = 1 / 2 := by
  simp [xiAux]

private theorem xiAux_one_sub (s : ℂ) : xiAux (1 - s) = xiAux s := by
  unfold xiAux
  rw [completedRiemannZeta₀_one_sub s]
  ring

private theorem differentiable_xiAux : Differentiable ℂ xiAux := by
  unfold xiAux
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1).div_const 2

private theorem xiAux_entireOfOrderAtMost_one : EntireOfOrderAtMost 1 xiAux := by
  refine (entireOfOrderAtMost_iff 1 xiAux).mpr ⟨differentiable_xiAux, fun ε hε => ?_⟩
  obtain ⟨C, hCpos, hC⟩ := completedRiemannZeta₀_order_one ε hε
  refine ⟨C + 3, by positivity, fun z => ?_⟩
  have h1z : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  have hpow : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (1 + ‖z‖)]
    exact Real.rpow_le_rpow_of_exponent_le h1z (by linarith)
  have hquad : ‖z * (z - 1)‖ ≤ 2 * Real.exp (1 + ‖z‖) := by
    have hzn : ‖z‖ ≤ 1 + ‖z‖ := by linarith
    have hz1 : ‖z - 1‖ ≤ 1 + ‖z‖ :=
      (norm_sub_le z 1).trans (by rw [norm_one]; linarith)
    have hsq : (1 + ‖z‖) ^ 2 ≤ 2 * Real.exp (1 + ‖z‖) := by
      have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 1 + ‖z‖) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      nlinarith
    calc
      ‖z * (z - 1)‖ = ‖z‖ * ‖z - 1‖ := norm_mul z (z - 1)
      _ ≤ (1 + ‖z‖) ^ 2 := by rw [sq]; exact mul_le_mul hzn hz1 (norm_nonneg _) (by positivity)
      _ ≤ 2 * Real.exp (1 + ‖z‖) := hsq
  have hquad_exp : ‖z * (z - 1)‖ ≤ 2 * Real.exp ((1 + ‖z‖) ^ (1 + ε)) :=
    hquad.trans (by gcongr)
  have hexp_ge : 1 ≤ Real.exp ((1 + ‖z‖) ^ (1 + ε)) :=
    Real.one_le_exp (by positivity)
  have h2_le : (2 : ℝ) ≤ Real.exp (1 + (1 + ‖z‖) ^ (1 + ε)) := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : (1 : ℝ) ≤ 1 + (1 + ‖z‖) ^ (1 + ε) := by
      linarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖z‖) (1 + ε)]
    exact h3.trans (Real.exp_le_exp.mpr h4)
  have hnorm : ‖xiAux z‖ ≤ Real.exp ((C + 1) * (1 + ‖z‖) ^ (1 + ε)) + 1 := by
    rw [xiAux, norm_div, Complex.norm_ofNat]
    have hnum : ‖z * (z - 1) * completedRiemannZeta₀ z + 1‖ ≤
        2 * Real.exp ((1 + ‖z‖) ^ (1 + ε)) * Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) + 1 := by
      refine (norm_add_le _ 1).trans ?_
      rw [norm_one, norm_mul]
      gcongr
      exact hC z
    have hmul : 2 * Real.exp ((1 + ‖z‖) ^ (1 + ε)) * Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) =
        2 * Real.exp ((C + 1) * (1 + ‖z‖) ^ (1 + ε)) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    linarith
  have hcomb : Real.exp ((C + 1) * (1 + ‖z‖) ^ (1 + ε)) + 1 ≤
      2 * Real.exp ((C + 1) * (1 + ‖z‖) ^ (1 + ε)) := by
    have h1le : 1 ≤ Real.exp ((C + 1) * (1 + ‖z‖) ^ (1 + ε)) :=
      Real.one_le_exp (mul_nonneg (by positivity) (by positivity))
    linarith
  calc
    ‖xiAux z‖ ≤ 2 * Real.exp ((C + 1) * (1 + ‖z‖) ^ (1 + ε)) := hnorm.trans hcomb
    _ ≤ Real.exp (1 + (1 + ‖z‖) ^ (1 + ε)) * Real.exp ((C + 1) * (1 + ‖z‖) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
    _ = Real.exp (1 + (C + 2) * (1 + ‖z‖) ^ (1 + ε)) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp ((C + 3) * (1 + ‖z‖) ^ (1 + ε)) := by
        gcongr
        have h1pow : 1 ≤ (1 + ‖z‖) ^ (1 + ε) := h1z.trans hpow
        linarith

/-- On `s ≠ 1`, `DirichletCharacter.LFunctionTrivChar₁ 1 s` equals `(s - 1) * riemannZeta s`. -/
theorem lfunctionTrivChar₁_apply_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs]
  simp

private theorem lfunctionTrivChar₁_apply_one :
    DirichletCharacter.LFunctionTrivChar₁ 1 1 = 1 := by
  simp [DirichletCharacter.LFunctionTrivChar₁]

private theorem div_two_add_one_ne_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) (m : ℕ) :
    w / 2 + 1 ≠ -(m : ℂ) := by
  intro hm
  have hre := congrArg Complex.re hm
  have h1 : w.re / 2 + 1 = -(m : ℝ) := by
    simpa [Complex.add_re, Complex.div_re, Complex.re_ofNat, Complex.im_ofNat] using hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem completedZetaFactor_eq_xiAux {s : ℂ}
    (hs : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ)) :
    completedZetaFactor s = xiAux s := by
  rw [completedZetaFactor_def]
  by_cases hs1 : s = 1
  · subst hs1
    rw [lfunctionTrivChar₁_apply_one, mul_one, xiAux_one]
    have hgamma : Complex.Gamma (1 / 2 + 1) = (1 / 2 : ℂ) * Complex.Gamma (1 / 2) :=
      Complex.Gamma_add_one (1 / 2) (by norm_num)
    have hpi : (Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * Complex.Gamma (1 / 2) = 1 := by
      rw [Complex.Gamma_one_half_eq, show (-(1 : ℂ) / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Complex.ofReal_cpow Real.pi_pos.le,
        ← Complex.ofReal_mul]
      norm_cast
      rw [← Real.rpow_add Real.pi_pos, neg_add_cancel, Real.rpow_zero]
    calc
      (Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * Complex.Gamma ((1 : ℂ) / 2 + 1)
          = (1 / 2 : ℂ) * ((Real.pi : ℂ) ^ (-(1 : ℂ) / 2) * Complex.Gamma (1 / 2)) := by
            rw [hgamma]; ring
      _ = 1 / 2 := by rw [hpi, mul_one]
  · rw [lfunctionTrivChar₁_apply_of_ne_one hs1, riemannZeta_eq_mul_completedRiemannZeta₀]
    set A : ℂ := (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1)
    have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hgam : Complex.Gamma (s / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero hs
    have hA : A ≠ 0 := mul_ne_zero hpi hgam
    have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hden : 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2 + 1) = 2 * A := by
      dsimp [A]; ring
    rw [hden]
    calc
      A * ((s - 1) * ((s * completedRiemannZeta₀ s - 1 - s / (1 - s)) / (2 * A)))
          = ((s - 1) * (s * completedRiemannZeta₀ s - 1 - s / (1 - s))) * (A / (2 * A)) := by
            ring
      _ = ((s - 1) * (s * completedRiemannZeta₀ s - 1 - s / (1 - s))) / 2 := by
            have hdiv : A / (2 * A) = (1 / 2 : ℂ) := by field_simp [hA]
            rw [hdiv]
            ring
      _ = xiAux s := by
            rw [xiAux]
            field_simp [hs1']
            ring

private theorem isOpen_div_two_add_one_ne_neg_nat :
    IsOpen {z : ℂ | ∀ m : ℕ, z / 2 + 1 ≠ -(m : ℂ)} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let N : ℕ := Nat.ceil ‖z / 2 + 1‖ + 1
  let S : Finset ℕ := Finset.range N
  have hS : ∀ m ∈ S, z / 2 + 1 ≠ -(m : ℂ) := fun m _ => hz m
  have hclosed : IsClosed (⋃ m ∈ S, {w : ℂ | w / 2 + 1 = -(m : ℂ)}) :=
    isClosed_biUnion_finset fun m _ => isClosed_eq (by fun_prop) continuous_const
  have hzS : z ∉ ⋃ m ∈ S, {w : ℂ | w / 2 + 1 = -(m : ℂ)} := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
    exact hS
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hzS
  refine Filter.mem_of_superset (Metric.ball_mem_nhds z (lt_min hrpos one_half_pos)) ?_
  intro w hw m
  have hwr : w ∈ Metric.ball z r := (Metric.mem_ball.mp hw).trans_le (min_le_left _ _)
  have hwn : ‖w - z‖ < 1 / 2 := by
    rw [← Complex.dist_eq]
    exact (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
  by_cases hm : m < N
  · have hmS : m ∈ S := Finset.mem_range.mpr hm
    have hcomp := hrball hwr
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hcomp
    exact hcomp m hmS
  · have hmN : N ≤ m := le_of_not_gt hm
    intro heq
    have hnorm : ‖w / 2 + 1 - (z / 2 + 1)‖ = ‖(w - z) / 2‖ := by ring_nf
    have hdist : ‖w / 2 + 1 - (z / 2 + 1)‖ < 1 / 4 := by
      rw [hnorm, norm_div, Complex.norm_ofNat]
      linarith
    have hge : (m : ℝ) - ‖z / 2 + 1‖ ≤ ‖(-(m : ℂ)) - (z / 2 + 1)‖ := by
      have htri := norm_sub_norm_le (-(m : ℂ)) (z / 2 + 1)
      simpa using htri
    have hceil : ‖z / 2 + 1‖ + 1 ≤ (m : ℝ) := by
      have h1 : ‖z / 2 + 1‖ ≤ (Nat.ceil ‖z / 2 + 1‖ : ℝ) := Nat.le_ceil _
      have h2 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN
      simp only [N, Nat.cast_add, Nat.cast_one] at h2
      linarith
    rw [heq] at hdist
    linarith

private theorem completedZetaFactor_eventuallyEq_xiAux {s : ℂ}
    (hs : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ)) :
    completedZetaFactor =ᶠ[𝓝 s] xiAux := by
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z : ℂ | ∀ m : ℕ, z / 2 + 1 ≠ -(m : ℂ)},
    isOpen_div_two_add_one_ne_neg_nat.mem_nhds hs, fun z hz => completedZetaFactor_eq_xiAux hz⟩

private theorem xiAux_ne_zero_of_not_mem_strip {z : ℂ}
    (hz : ¬ (0 < z.re ∧ z.re < 1)) :
    xiAux z ≠ 0 := by
  have hge1 : ∀ w : ℂ, 1 ≤ w.re → xiAux w ≠ 0 := by
    intro w hw
    by_cases hw1 : w = 1
    · rw [hw1, xiAux_one]; norm_num
    · have hm : ∀ m : ℕ, w / 2 + 1 ≠ -(m : ℂ) :=
        div_two_add_one_ne_neg_nat_of_re_pos (by linarith)
      rw [← completedZetaFactor_eq_xiAux hm, completedZetaFactor_def,
        lfunctionTrivChar₁_apply_of_ne_one hw1]
      refine mul_ne_zero (mul_ne_zero ?_ (Complex.Gamma_ne_zero hm))
        (mul_ne_zero (sub_ne_zero.mpr hw1) (riemannZeta_ne_zero_of_one_le_re hw))
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  rcases not_and_or.mp hz with hle0 | hge1'
  · rw [← xiAux_one_sub z]
    exact hge1 (1 - z) (by simp; linarith [not_lt.mp hle0])
  · exact hge1 z (not_lt.mp hge1')

private theorem divisor_xiAux_eq_divisor_riemannZeta (z : ℂ) :
    MeromorphicOn.divisor xiAux Set.univ z =
      MeromorphicOn.divisor riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hmero_xi : MeromorphicOn xiAux Set.univ :=
    (analyticOnNhd_univ_iff_differentiable.mpr differentiable_xiAux).meromorphicOn
  have hana_zeta : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono fun w hw h1 => by
      have hw1 : w = 1 := Set.mem_singleton_iff.mp h1
      rw [hw1] at hw
      exact absurd hw.2 (by norm_num)
  by_cases hzU : z ∈ U
  · have hm : ∀ w ∈ U, ∀ m : ℕ, w / 2 + 1 ≠ -(m : ℂ) :=
      fun w hw => div_two_add_one_ne_neg_nat_of_re_pos hw.1
    let g : ℂ → ℂ := fun w => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2 + 1) * (w - 1)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hg_ana : AnalyticAt ℂ g z := by
      have hd_g : DifferentiableOn ℂ g U := fun w hw =>
        (((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi)).mul
          ((Complex.differentiableAt_Gamma _ (hm w hw)).comp w
            ((differentiableAt_id.div_const 2).add_const 1))).mul
          (differentiableAt_id.sub_const 1) |>.differentiableWithinAt
      exact hd_g.analyticAt (hU.mem_nhds hzU)
    have hgz : g z ≠ 0 := by
      have hz1 : z ≠ 1 := fun h => by
        rw [h] at hzU
        exact absurd hzU.2 (by norm_num)
      exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
        (Complex.Gamma_ne_zero (hm z hzU))) (sub_ne_zero.mpr hz1)
    have heq : xiAux =ᶠ[𝓝 z] g * riemannZeta := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hzU, fun w hw => ?_⟩
      have hw1 : w ≠ 1 := fun h => by
        rw [h] at hw
        exact absurd hw.2 (by norm_num)
      rw [← completedZetaFactor_eq_xiAux (hm w hw), completedZetaFactor_def,
        lfunctionTrivChar₁_apply_of_ne_one hw1]
      simp only [g, Pi.mul_apply]
      ring
    rw [MeromorphicOn.divisor_apply hmero_xi (Set.mem_univ z),
      MeromorphicOn.divisor_apply hana_zeta.meromorphicOn hzU,
      meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
      meromorphicOrderAt_mul_of_ne_zero hg_ana hgz]
  · have hxi_ne : xiAux z ≠ 0 := xiAux_ne_zero_of_not_mem_strip hzU
    have hzero_zeta : MeromorphicOn.divisor riemannZeta U z = 0 := by
      by_contra hne
      exact hzU ((MeromorphicOn.divisor riemannZeta U).supportWithinDomain hne)
    rw [MeromorphicOn.divisor_apply hmero_xi (Set.mem_univ z), hzero_zeta,
      (differentiable_xiAux.analyticAt z).meromorphicOrderAt_eq,
      (differentiable_xiAux.analyticAt z).analyticOrderAt_eq_zero.mpr hxi_ne]
    rfl

private noncomputable def divisorZeroEquiv :
    DivisorZeroIndex₀ xiAux Set.univ ≃
      DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} where
  toFun p :=
    { val := p.val
      ne_zero := p.ne_zero
      idx := p.idx
      idx_lt := by
        simpa only [← divisor_xiAux_eq_divisor_riemannZeta p.val] using p.idx_lt }
  invFun p :=
    { val := p.val
      ne_zero := p.ne_zero
      idx := p.idx
      idx_lt := by
        simpa only [divisor_xiAux_eq_divisor_riemannZeta p.val] using p.idx_lt }
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Every `DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}` lies strictly inside
the critical strip `0 < z.re < 1`. -/
theorem divisorZeroIndex_zeta_mem_strip
    (p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}) :
    0 < p.val.re ∧ p.val.re < 1 :=
  (MeromorphicOn.divisor riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}).supportWithinDomain
    p.val_mem_support

/-- Every `DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}` is a zero of
`riemannZeta`. -/
theorem divisorZeroIndex_zeta_eq_zero
    (p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}) :
    riemannZeta p.val = 0 := by
  have hmem := divisorZeroIndex_zeta_mem_strip p
  have hana : AnalyticOnNhd ℂ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    analyticOn_riemannZeta.mono fun w hw h1 => by rw [h1] at hw; norm_num at hw
  have hpos : 0 < MeromorphicOn.divisor riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} p.val :=
    p.divisor_pos
  rw [divisor_eq_analyticOrderNatAt hana hmem] at hpos
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)

/-- The reciprocal squares of nontrivial Riemann zeta zeros (counted with multiplicity) are
summable. -/
theorem summable_inv_sq_riemannZeta_zeros :
    Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      ‖p.val‖⁻¹ ^ (2 : ℕ)) := by
  have hsum := xiAux_entireOfOrderAtMost_one.summable_norm_inv_pow_divisorZeroIndex₀
  have hfloor : Nat.floor (1 : ℝ) + 1 = 2 := by norm_num
  rw [hfloor] at hsum
  exact (divisorZeroEquiv.symm.summable_iff (f := fun p : DivisorZeroIndex₀ xiAux Set.univ =>
    ‖p.val‖⁻¹ ^ (2 : ℕ))).mpr hsum

private theorem xiAux_logDeriv_zero :
    logDeriv xiAux 0 = -completedRiemannZeta₀ 0 := by
  have hid : HasDerivAt (fun w : ℂ => w) 1 0 := hasDerivAt_id 0
  have hq : HasDerivAt (fun w : ℂ => w * (w - 1)) (-1) 0 := by
    convert hid.fun_mul (hid.sub_const 1) using 1
    norm_num
  have hΛ : HasDerivAt completedRiemannZeta₀ (deriv completedRiemannZeta₀ 0) 0 :=
    (differentiable_completedZeta₀ 0).hasDerivAt
  have hmul : HasDerivAt (fun w => w * (w - 1) * completedRiemannZeta₀ w)
      (-completedRiemannZeta₀ 0) 0 := by
    convert hq.fun_mul hΛ using 1
    norm_num
  have hxi : HasDerivAt xiAux (-completedRiemannZeta₀ 0 / 2) 0 :=
    (hmul.add_const 1).div_const 2
  rw [logDeriv_apply, hxi.deriv, xiAux_zero]
  ring

private theorem xiAux_hadamard_logDeriv_eq {P : Polynomial ℂ}
    (hsum_xi : Summable (fun p : DivisorZeroIndex₀ xiAux Set.univ => ‖p.val‖⁻¹ ^ (2 : ℕ)))
    (hPeq' : ∀ z : ℂ, xiAux z =
      Complex.exp (Polynomial.eval z P) * divisorCanonicalProduct 1 xiAux Set.univ z)
    (z : ℂ) (hz : ∀ p : DivisorZeroIndex₀ xiAux Set.univ, z ≠ p.val) :
    logDeriv xiAux z = Polynomial.eval z (Polynomial.derivative P) +
      ∑' p : DivisorZeroIndex₀ xiAux Set.univ, (1 / (z - p.val) + 1 / p.val) := by
  have hexp_ne : Complex.exp (Polynomial.eval z P) ≠ 0 := Complex.exp_ne_zero _
  have hprod_ne : divisorCanonicalProduct 1 xiAux Set.univ z ≠ 0 :=
    (divisorCanonicalProduct_eq_zero_iff hsum_xi).not.mpr fun ⟨p, hp⟩ => hz p hp.symm
  have hd_poly : DifferentiableAt ℂ (fun w => Polynomial.eval w P) z :=
    (Polynomial.hasDerivAt P z).differentiableAt
  have hd_exp : DifferentiableAt ℂ (fun w => Complex.exp (Polynomial.eval w P)) z :=
    hd_poly.cexp
  have hd_prod : DifferentiableAt ℂ (divisorCanonicalProduct 1 xiAux Set.univ) z :=
    (differentiable_divisorCanonicalProduct hsum_xi).differentiableAt
  have hfun : xiAux = fun w =>
      Complex.exp (Polynomial.eval w P) * divisorCanonicalProduct 1 xiAux Set.univ w :=
    funext hPeq'
  have hmul := logDeriv_fun_mul z hexp_ne hprod_ne hd_exp hd_prod
  have hderiv_exp : logDeriv (fun w => Complex.exp (Polynomial.eval w P)) z =
      Polynomial.eval z (Polynomial.derivative P) := by
    have hp := (Polynomial.hasDerivAt P z).cexp
    rw [logDeriv_apply, hp.deriv]
    field_simp [hexp_ne]
  conv_lhs => rw [hfun]
  rw [hmul, hderiv_exp, logDeriv_divisorCanonicalProduct_one_eq_tsum hsum_xi hz]

private theorem xiAux_logDeriv_tsum {s : ℂ} (hs : xiAux s ≠ 0) :
    logDeriv xiAux s =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (s - p.val) + 1 / p.val) - completedRiemannZeta₀ 0 := by
  have hnot : ∃ z : ℂ, xiAux z ≠ 0 := ⟨0, by rw [xiAux_zero]; norm_num⟩
  obtain ⟨P, hPdeg, hPeq⟩ :=
    hadamard_factorization_of_order (ρ := 1) zero_le_one hnot xiAux_entireOfOrderAtMost_one
  have hfloor : Nat.floor (1 : ℝ) = 1 := by norm_num
  rw [hfloor] at hPdeg hPeq
  have hord0 : analyticOrderNatAt xiAux 0 = 0 := by
    have hne0 : xiAux 0 ≠ 0 := by rw [xiAux_zero]; norm_num
    simp [analyticOrderNatAt, (differentiable_xiAux.analyticAt 0).analyticOrderAt_eq_zero.mpr hne0]
  have hPeq' : ∀ z : ℂ, xiAux z =
      Complex.exp (Polynomial.eval z P) * divisorCanonicalProduct 1 xiAux Set.univ z :=
    fun z => by simpa [hord0] using hPeq z
  have hsum_xi : Summable (fun p : DivisorZeroIndex₀ xiAux Set.univ => ‖p.val‖⁻¹ ^ (2 : ℕ)) :=
    (divisorZeroEquiv.symm.summable_iff (f := fun p : DivisorZeroIndex₀ xiAux Set.univ =>
      ‖p.val‖⁻¹ ^ (2 : ℕ))).mp summable_inv_sq_riemannZeta_zeros
  have hs_ne : ∀ p : DivisorZeroIndex₀ xiAux Set.univ, s ≠ p.val := fun p hsp =>
    hs (by rw [hsp, hPeq' p.val, divisorCanonicalProduct_apply_eq_zero 1 p, mul_zero])
  have hdeg_deriv : (Polynomial.derivative P).natDegree = 0 := by
    have hnat : P.natDegree ≤ 1 :=
      Polynomial.natDegree_le_iff_degree_le.mpr (by exact_mod_cast hPdeg)
    exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_derivative_le P).trans (by omega))
  have hderiv_const : ∀ z : ℂ, Polynomial.eval z (Polynomial.derivative P) =
      Polynomial.eval 0 (Polynomial.derivative P) := fun z => by
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg_deriv.le]
    simp
  have h0 := xiAux_hadamard_logDeriv_eq hsum_xi hPeq' 0 (fun p h => p.ne_zero h.symm)
  have hsum0 :
      ∑' p : DivisorZeroIndex₀ xiAux Set.univ, (1 / ((0 : ℂ) - p.val) + 1 / p.val) = 0 := by
    simp
  rw [hsum0, add_zero] at h0
  rw [xiAux_hadamard_logDeriv_eq hsum_xi hPeq' s hs_ne, hderiv_const s, ← h0, xiAux_logDeriv_zero,
    ← divisorZeroEquiv.symm.tsum_eq]
  simp only [divisorZeroEquiv, Equiv.coe_fn_symm_mk]
  ring

private theorem xiAux_logDeriv_one : logDeriv xiAux 1 = completedRiemannZeta₀ 0 := by
  have hcomp : xiAux = xiAux ∘ (fun w : ℂ => 1 - w) := funext fun w => (xiAux_one_sub w).symm
  have hd_sub : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
  have hlog0 : logDeriv xiAux 0 = -logDeriv xiAux 1 := by
    conv_lhs => rw [hcomp]
    rw [logDeriv_comp differentiable_xiAux.differentiableAt hd_sub.differentiableAt, hd_sub.deriv]
    simp
  rw [xiAux_logDeriv_zero] at hlog0
  exact neg_inj.mp hlog0.symm

private theorem divisor_xiAux_one_sub (z : ℂ) :
    MeromorphicOn.divisor xiAux Set.univ (1 - z) = MeromorphicOn.divisor xiAux Set.univ z := by
  have hana : AnalyticOnNhd ℂ xiAux Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr differentiable_xiAux
  rw [divisor_eq_analyticOrderNatAt hana (Set.mem_univ (1 - z)),
    divisor_eq_analyticOrderNatAt hana (Set.mem_univ z)]
  have hg : AnalyticAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
  have hg' : deriv (fun w : ℂ => 1 - w) z ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    rw [hd.deriv]
    norm_num
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := xiAux) hg hg'
  have hfun : (xiAux ∘ fun w : ℂ => 1 - w) = xiAux := funext xiAux_one_sub
  rw [hfun] at hcomp
  simp [analyticOrderNatAt, hcomp]

private noncomputable def oneSubZeroMap
    (p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}) :
    DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} where
  val := 1 - p.val
  ne_zero := by
    have hmem := divisorZeroIndex_zeta_mem_strip p
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  idx := p.idx
  idx_lt := by
    rw [← divisor_xiAux_eq_divisor_riemannZeta (1 - p.val), divisor_xiAux_one_sub,
      divisor_xiAux_eq_divisor_riemannZeta p.val]
    exact p.idx_lt

private noncomputable def oneSubDivisorEquiv :
    DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} ≃
      DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} where
  toFun := oneSubZeroMap
  invFun := oneSubZeroMap
  left_inv p := by ext <;> simp [oneSubZeroMap]
  right_inv p := by ext <;> simp [oneSubZeroMap]

/-- Real parts `(1 / p.val).re` are absolutely summable over nontrivial Riemann zeta zeros. -/
theorem summable_re_inv_riemannZeta_zeros :
    Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      (1 / p.val).re) := by
  refine summable_inv_sq_riemannZeta_zeros.of_norm_bounded fun p => ?_
  have hmem := divisorZeroIndex_zeta_mem_strip p
  have hre_eq : (1 / p.val).re = p.val.re / ‖p.val‖ ^ 2 := by
    have hns : Complex.normSq p.val = ‖p.val‖ ^ 2 := Complex.normSq_eq_norm_sq p.val
    rw [one_div, Complex.inv_re, hns]
  rw [Real.norm_of_nonneg (by rw [hre_eq]; exact div_nonneg hmem.1.le (sq_nonneg _)), hre_eq]
  simpa [one_div, inv_pow] using div_le_div_of_nonneg_right hmem.2.le (sq_nonneg ‖p.val‖)

/-- Real parts `(1 / (s - p.val)).re` are summable over nontrivial Riemann zeta zeros for any
`s : ℂ`. -/
theorem summable_re_inv_sub_riemannZeta_zeros (s : ℂ) :
    Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      (1 / (s - p.val)).re) := by
  refine (summable_inv_sq_riemannZeta_zeros.mul_left (4 * (‖s‖ + 1))).of_norm_bounded_eventually ?_
  have hlim : Filter.Tendsto
      (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} => ‖p.val‖)
      Filter.cofinite Filter.atTop :=
    tendsto_norm_cofinite_of_summable_inv_pow summable_inv_sq_riemannZeta_zeros (fun p => p.ne_zero)
  filter_upwards [(Filter.tendsto_atTop.1 hlim) (max 1 (2 * ‖s‖))] with p hp
  have hmem := divisorZeroIndex_zeta_mem_strip p
  have hp1 : 1 ≤ ‖p.val‖ := le_trans (le_max_left _ _) hp
  have hps : 2 * ‖s‖ ≤ ‖p.val‖ := le_trans (le_max_right _ _) hp
  have hsub : ‖p.val‖ / 2 ≤ ‖s - p.val‖ := by
    have htri := norm_sub_norm_le p.val s
    rw [norm_sub_rev] at htri
    linarith
  have hns : Complex.normSq (s - p.val) = ‖s - p.val‖ ^ 2 := Complex.normSq_eq_norm_sq (s - p.val)
  have hre_bd : |s.re - p.val.re| ≤ ‖s‖ + 1 := by
    have h1 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    have h2 : |p.val.re| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2.le⟩
    exact (abs_sub s.re p.val.re).trans (add_le_add h1 h2)
  have hnorm_re : ‖(1 / (s - p.val)).re‖ = |s.re - p.val.re| / ‖s - p.val‖ ^ 2 := by
    rw [re_inv_sub_eq, ← show Complex.normSq (s - p.val) =
        (s.re - p.val.re) ^ 2 + (s.im - p.val.im) ^ 2 from by simp [Complex.normSq_apply, sq],
      hns, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖s - p.val‖)]
  have hden : ‖p.val‖ ^ 2 / 4 ≤ ‖s - p.val‖ ^ 2 := by
    have h0 : 0 ≤ ‖p.val‖ / 2 := by positivity
    nlinarith
  have hppos : 0 < ‖p.val‖ := by linarith
  have hdiv : (‖s‖ + 1) / ‖s - p.val‖ ^ 2 ≤ 4 * (‖s‖ + 1) * ‖p.val‖⁻¹ ^ 2 := by
    calc
      (‖s‖ + 1) / ‖s - p.val‖ ^ 2 ≤ (‖s‖ + 1) / (‖p.val‖ ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 4 * (‖s‖ + 1) * ‖p.val‖⁻¹ ^ 2 := by
          rw [inv_pow]
          field_simp [hppos.ne']
  exact hnorm_re.symm ▸ ((div_le_div_of_nonneg_right hre_bd (sq_nonneg _)).trans hdiv)

/-- Unconditional Kadiri constant-cancellation identity (`Kadiri 2005`, p. 13:
`Re B = -∑_ρ Re(1 / ρ)`), formulated here as `(completedRiemannZeta₀ 0).re = ∑' ρ, (1 / ρ).re`. -/
theorem re_completedRiemannZeta₀_zero_eq_tsum :
    (completedRiemannZeta₀ 0).re =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re := by
  have htsum1 := xiAux_logDeriv_tsum (s := 1) (by rw [xiAux_one]; norm_num)
  rw [xiAux_logDeriv_one] at htsum1
  have hsum_pair : Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      1 / (1 - p.val) + 1 / p.val) := by
    have hne : ∀ p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 : ℂ) ≠ p.val := by
      intro p h
      have hmem := divisorZeroIndex_zeta_mem_strip p
      rw [← h] at hmem
      norm_num at hmem
    simpa using summable_logDerivTerms_divisorZeroIndex₀ summable_inv_sq_riemannZeta_zeros hne
  have h2eq : 2 * completedRiemannZeta₀ 0 =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (1 - p.val) + 1 / p.val) := by
    linear_combination htsum1
  have hre : 2 * (completedRiemannZeta₀ 0).re =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (1 - p.val) + 1 / p.val).re := by
    have h1 := congrArg Complex.re h2eq
    rw [show (2 * completedRiemannZeta₀ 0).re = 2 * (completedRiemannZeta₀ 0).re by simp,
      Complex.re_tsum hsum_pair] at h1
    exact h1
  have hsum1 : Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      (1 / (1 - p.val)).re) := summable_re_inv_sub_riemannZeta_zeros 1
  have hsum2 : Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
      (1 / p.val).re) := summable_re_inv_riemannZeta_zeros
  have heq_sym :
      (∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / (1 - p.val)).re) =
        ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re :=
    oneSubDivisorEquiv.tsum_eq (fun p => (1 / p.val).re)
  have hsplit :
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (1 - p.val) + 1 / p.val).re =
      2 * ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re := by
    simp only [Complex.add_re]
    rw [hsum1.tsum_add hsum2, heq_sym, two_mul]
  linarith

/-- Unconditional Hadamard logarithmic-derivative series for `completedZetaFactor`. -/
theorem logDeriv_completedZetaFactor_eq_tsum {s : ℂ}
    (hs : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ))
    (hz : DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0) :
    logDeriv completedZetaFactor s =
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (s - p.val) + 1 / p.val) - completedRiemannZeta₀ 0 := by
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hgam : Complex.Gamma (s / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero hs
  have hcf : completedZetaFactor s ≠ 0 := by
    rw [completedZetaFactor_def]
    exact mul_ne_zero (mul_ne_zero hpi hgam) hz
  have hxi : xiAux s ≠ 0 := (completedZetaFactor_eq_xiAux hs).symm ▸ hcf
  have hld : logDeriv completedZetaFactor s = logDeriv xiAux s :=
    (logDeriv_congr_nhds (completedZetaFactor_eventuallyEq_xiAux hs)).eq_of_nhds
  rw [hld, xiAux_logDeriv_tsum hxi]

/-- Unconditional Hadamard logarithmic-derivative expansion of `riemannZeta` away from `1`, the
negative even integers (poles of `Γ(s / 2 + 1)`), and zeta zeros. -/
theorem logDeriv_riemannZeta_eq_tsum {s : ℂ} (hs1 : s ≠ 1)
    (hs : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ)) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      (1 / 2 : ℂ) * Real.log Real.pi - (1 / 2 : ℂ) * Complex.digamma (s / 2 + 1) -
        1 / (s - 1) - completedRiemannZeta₀ 0 +
      ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
        (1 / (s - p.val) + 1 / p.val) := by
  have hpi₀ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hpi₀)
  have hgam : Complex.Gamma (s / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hL : DirichletCharacter.LFunctionTrivChar₁ 1 s ≠ 0 := by
    rw [lfunctionTrivChar₁_apply_of_ne_one hs1]
    exact mul_ne_zero hs1' hz
  have hd_pi : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi₀)
  have hd_gam : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2 + 1)) s :=
    (Complex.differentiableAt_Gamma _ hs).comp s ((differentiableAt_id.div_const 2).add_const 1)
  have hd_L : DifferentiableAt ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) s :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ 1 s
  have hcf_fun : completedZetaFactor = fun z =>
      ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1)) *
        DirichletCharacter.LFunctionTrivChar₁ 1 z := funext completedZetaFactor_def
  have hmul1 : logDeriv completedZetaFactor s =
      logDeriv (fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1)) s +
        logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s := by
    conv_lhs => rw [hcf_fun]
    exact logDeriv_fun_mul s (mul_ne_zero hpi hgam) hL (hd_pi.mul hd_gam) hd_L
  have hmul2 : logDeriv (fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2 + 1)) s =
      logDeriv (fun z => (Real.pi : ℂ) ^ (-z / 2)) s +
        logDeriv (fun z => Complex.Gamma (z / 2 + 1)) s :=
    logDeriv_fun_mul s hpi hgam hd_pi hd_gam
  have hld_pi : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s =
      -(1 / 2 : ℂ) * Real.log Real.pi := by
    have hp : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s := by
      simpa using (hasDerivAt_id s).neg.div_const 2
    have hd := hp.const_cpow (Or.inl hpi₀)
    rw [logDeriv_apply, hd.deriv, Complex.ofReal_log Real.pi_pos.le]
    field_simp [hpi]
  have hld_gam : logDeriv (fun z : ℂ => Complex.Gamma (z / 2 + 1)) s =
      (1 / 2 : ℂ) * Complex.digamma (s / 2 + 1) := by
    have hg : HasDerivAt (fun z : ℂ => z / 2 + 1) (1 / 2) s := by
      simpa using ((hasDerivAt_id s).div_const 2).add_const 1
    exact hg.logDeriv_Gamma hs
  have hld_L : logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s =
      1 / (s - 1) + logDeriv riemannZeta s := by
    have heq : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 s]
        fun z : ℂ => (z - 1) * riemannZeta z := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{1}ᶜ, isOpen_compl_singleton.mem_nhds hs1,
        fun z hz1 => lfunctionTrivChar₁_apply_of_ne_one hz1⟩
    have hd_sub : DifferentiableAt ℂ (fun z : ℂ => z - 1) s :=
      ((hasDerivAt_id s).sub_const 1).differentiableAt
    rw [(logDeriv_congr_nhds heq).eq_of_nhds,
      logDeriv_fun_mul s hs1' hz hd_sub (differentiableAt_riemannZeta hs1)]
    have hlin : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
      have hd : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
      rw [logDeriv_apply, hd.deriv]
    rw [hlin]
  have hcf := logDeriv_completedZetaFactor_eq_tsum hs hL
  rw [hmul1, hmul2, hld_pi, hld_gam, hld_L] at hcf
  linear_combination hcf

/-- Kadiri (2005), §1 eq. (1) on p. 3 and §3 p. 13: unconditional real-part Hadamard expansion of
`-ζ'(s)/ζ(s)` with constant-term cancellation `Re B = -∑_ρ Re(1 / ρ)`. -/
theorem neg_re_logDeriv_riemannZeta_eq_kadiri {s : ℂ} (hs1 : s ≠ 1)
    (hs : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ)) (hz : riemannZeta s ≠ 0) :
    (-logDeriv riemannZeta s).re =
      -(1 / 2) * Real.log Real.pi + (1 / 2) * (Complex.digamma (s / 2 + 1)).re +
        (1 / (s - 1)).re -
        ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
          (1 / (s - p.val)).re := by
  have hne : ∀ p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, s ≠ p.val :=
    fun p h => hz (h ▸ divisorZeroIndex_zeta_eq_zero p)
  have hsum_terms :
      Summable (fun p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} =>
        1 / (s - p.val) + 1 / p.val) := by
    simpa using summable_logDerivTerms_divisorZeroIndex₀ summable_inv_sq_riemannZeta_zeros hne
  have hre_tsum :
      (∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
          (1 / (s - p.val) + 1 / p.val)).re =
        (∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
            (1 / (s - p.val)).re) +
          ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}, (1 / p.val).re := by
    rw [Complex.re_tsum hsum_terms]
    simp only [Complex.add_re]
    exact (summable_re_inv_sub_riemannZeta_zeros s).tsum_add summable_re_inv_riemannZeta_zeros
  have hhalf_mul : ∀ x : ℂ, ((1 / 2 : ℂ) * x).re = (1 / 2 : ℝ) * x.re := fun x => by
    have hr : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have hi : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [Complex.mul_re, hr, hi]
    ring
  have hre_eq := congrArg Complex.re (logDeriv_riemannZeta_eq_tsum hs1 hs hz)
  simp only [Complex.add_re, Complex.sub_re] at hre_eq
  rw [hhalf_mul, Complex.ofReal_re, hhalf_mul, hre_tsum,
    re_completedRiemannZeta₀_zero_eq_tsum] at hre_eq
  rw [Complex.neg_re, hre_eq]
  ring

/-- Kadiri (2005), §1 p. 3: for `1 < s.re`, every zero-sum term `(1 / (s - ρ)).re` is positive,
hence `0 ≤ ∑' ρ, (1 / (s - ρ)).re`. -/
theorem tsum_re_inv_sub_zeta_zeros_nonneg_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    0 ≤ ∑' p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1},
      (1 / (s - p.val)).re := by
  refine tsum_nonneg fun p => ?_
  have hmem := divisorZeroIndex_zeta_mem_strip p
  exact re_inv_sub_nonneg_of_re_le (by linarith [hmem.2])

/-- Specialization of `neg_re_logDeriv_riemannZeta_eq_kadiri` to `1 < s.re` together with Kadiri's
drop-the-zeros upper bound
`Re(-ζ'(s)/ζ(s)) ≤ -(1/2) log π + (1/2) Re ψ(s/2 + 1) + Re(1/(s - 1))`. -/
theorem neg_re_logDeriv_riemannZeta_le_kadiri_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (-logDeriv riemannZeta s).re ≤
      -(1 / 2) * Real.log Real.pi + (1 / 2) * (Complex.digamma (s / 2 + 1)).re +
        (1 / (s - 1)).re := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
  have hm : ∀ m : ℕ, s / 2 + 1 ≠ -(m : ℂ) :=
    div_two_add_one_ne_neg_nat_of_re_pos (by linarith)
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have heq := neg_re_logDeriv_riemannZeta_eq_kadiri hs1 hm hz
  linarith [tsum_re_inv_sub_zeta_zeros_nonneg_of_one_lt_re hs]

private example :
    hadamardGenusOneFactor 2 0 = 1 ∧
    centeredHadamardOrbitBlock (1 / 2 + Complex.I) (1 / 2 + Complex.I) = 0 ∧
    (0 : ℝ) ≤ (1 / ((2 : ℂ) - (1 / 2 + Complex.I)) + 1 / ((2 : ℂ) - star (1 / 2 + Complex.I)) +
      1 / ((2 : ℂ) - (1 - (1 / 2 + Complex.I))) +
      1 / ((2 : ℂ) - (1 - star (1 / 2 + Complex.I)))).re := by
  refine ⟨by simp [hadamardGenusOneFactor_eq], ?_, ?_⟩
  · exact (centeredHadamardOrbitBlock_eq_zero_iff (by norm_num [Complex.ext_iff])).mpr (Or.inl rfl)
  · exact re_inv_orbit_nonneg_of_re_mem (by norm_num) (by norm_num)

end Cslib.ForMathlib.NumberTheory

end
