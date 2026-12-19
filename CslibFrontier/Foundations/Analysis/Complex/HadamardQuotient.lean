/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct

import CslibFrontier.Foundations.Analysis.Complex.DivisorQuotient
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Tactic.FieldSimp

/-!
# Hadamard quotient

For an entire function `f : ℂ → ℂ`, this module defines the Hadamard canonical-product denominator
`hadamardDenom m f z = z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z`
and proves that when `f` is nontrivial and the nonzero divisor indices satisfy
`Summable (fun p => ‖p.val‖⁻¹ ^ (m + 1))`, the quotient `f / hadamardDenom m f` admits an entire
zero-free representative `H : ℂ → ℂ` with
`f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z` for all `z : ℂ`.

This module is an intermediate building block supporting Hadamard factorization ([Hadamard1893],
Part II, §§27–28, pp. 201–204 and §32, pp. 208–209): it factors out the origin zero order (§27,
p. 201) and forms the entire zero-free quotient `F / (z ^ k * Φ)` via meromorphic normal form (§28,
p. 204), without proving the growth bound on `H` (§32, pp. 208–209) or assembling full finite-order
Hadamard factorization (deferred to a follow-up module).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization`), reusing
`DivisorCanonicalProduct` and `DivisorQuotient`, replacing `Metric.annulusIcc` with
`Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁`, dropping unnecessary `f ≠ 0` hypotheses on
`hadamardDenom` order/divisor identities, and omitting unused centered definitions.

## Main definitions

* `Cslib.ForMathlib.Complex.hadamardDenom`: the denominator
  `z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z`.

## Main results

* `Cslib.ForMathlib.Complex.differentiable_hadamardDenom`: `hadamardDenom m f` is entire under
  inverse-power summability.
* `Cslib.ForMathlib.Complex.hadamardDenom_eq_zero_iff`: for nontrivial entire `f`,
  `hadamardDenom m f` has the same zero set as `f`.
* `Cslib.ForMathlib.Complex.analyticOrderNatAt_hadamardDenom_eq` and
  `Cslib.ForMathlib.Complex.divisor_hadamardDenom_eq`: `hadamardDenom m f` matches the
  `analyticOrderNatAt` and `MeromorphicOn.divisor` of `f` on `Set.univ`.
* `Cslib.ForMathlib.Complex.divisor_hadamardQuotient_eq_zero`: the quotient `f / hadamardDenom m f`
  has zero divisor on `Set.univ`.
* `Cslib.ForMathlib.Complex.exists_entire_nonzero_hadamardQuotient`: existence of an entire
  zero-free `H` satisfying
  `f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z`.
* `Cslib.ForMathlib.Complex.bddAbove_norm_divisorCanonicalProduct_div_pow_annulus`: boundedness
  of `‖divisorCanonicalProduct m f U z / (z - z₀) ^ k‖` on compact annuli
  `Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁` with `0 < r₁`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Set Topology

namespace Cslib.ForMathlib.Complex

/-- The denominator `z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z` in the
Hadamard quotient construction. -/
def hadamardDenom (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z

/-- Defining formula for `hadamardDenom`. -/
theorem hadamardDenom_def (m : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    hadamardDenom m f z = z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z := by
  unfold hadamardDenom
  rfl

/-- Under inverse-power summability of the nonzero divisor indices, `hadamardDenom m f` is entire.
-/
@[fun_prop]
theorem differentiable_hadamardDenom (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (hadamardDenom m f) := by
  rw [funext (hadamardDenom_def m f)]
  exact (differentiable_id.pow _).mul (differentiable_divisorCanonicalProduct h_sum)

private lemma meromorphicOrderAt_ne_top_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) (z : ℂ) :
    meromorphicOrderAt f z ≠ ⊤ := by
  have hfan : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hne : analyticOrderAt f z ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero hfan isPreconnected_univ
      (let ⟨w, hw⟩ := hnot; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  rw [(hf.analyticAt z).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hne]
  simp

/-- For a nontrivial entire function `f` satisfying canonical-product summability,
`hadamardDenom m f` has the exact same zero set as `f`. -/
theorem hadamardDenom_eq_zero_iff {m : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ w : ℂ, f w ≠ 0)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) {z : ℂ} :
    hadamardDenom m f z = 0 ↔ f z = 0 := by
  have hfan : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hneTop : analyticOrderAt f z ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero hfan isPreconnected_univ
      (let ⟨w, hw⟩ := hnot; ⟨w, mem_univ w, hw⟩) (mem_univ z)
  rw [hadamardDenom_def, mul_eq_zero, pow_eq_zero_iff', divisorCanonicalProduct_eq_zero_iff h_sum]
  refine ⟨?_, fun hfz => ?_⟩
  · rintro (⟨rfl, hord⟩ | ⟨p, rfl⟩)
    · exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hord
    · by_contra hfp
      have hord0 : analyticOrderNatAt f p.val = 0 := by
        rw [analyticOrderNatAt, (hf.analyticAt p.val).analyticOrderAt_eq_zero.2 hfp]
        rfl
      have hdiv : MeromorphicOn.divisor f Set.univ p.val = 0 := by
        rw [divisor_eq_analyticOrderNatAt hfan (mem_univ p.val), hord0, Nat.cast_zero]
      exact p.divisor_ne_zero hdiv
  · by_cases hz0 : z = 0
    · subst hz0
      left
      refine ⟨rfl, fun h0 => ?_⟩
      have hat : analyticOrderAt f 0 = 0 := by
        rw [← Nat.cast_analyticOrderNatAt hneTop, h0, Nat.cast_zero]
      exact ((hf.analyticAt 0).analyticOrderAt_eq_zero.1 hat) hfz
    · right
      exact exists_divisorZeroIndex₀_of_eq_zero hfan (mem_univ z) hz0 hneTop hfz

/-- At every point `z : ℂ`, `hadamardDenom m f` has the same `analyticOrderNatAt` as `f`
(both equal `0` when `f ≡ 0`). -/
theorem analyticOrderNatAt_hadamardDenom_eq (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) (z : ℂ) :
    analyticOrderNatAt (hadamardDenom m f) z = analyticOrderNatAt f z := by
  have hfan : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hpowA : AnalyticAt ℂ (fun w : ℂ => w ^ analyticOrderNatAt f 0) z :=
    (analyticAt_id.pow (analyticOrderNatAt f 0))
  have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f Set.univ) z :=
    (differentiable_divisorCanonicalProduct h_sum).analyticAt z
  have hmul : analyticOrderAt (hadamardDenom m f) z =
      analyticOrderAt (fun w : ℂ => w ^ analyticOrderNatAt f 0) z +
        analyticOrderAt (divisorCanonicalProduct m f Set.univ) z := by
    rw [funext (hadamardDenom_def m f)]
    exact analyticOrderAt_fun_mul hpowA hcprodA
  rw [analyticOrderNatAt, hmul, analyticOrderAt_divisorCanonicalProduct h_sum z]
  by_cases hz0 : z = 0
  · subst hz0
    have hpow0 : analyticOrderAt (fun w : ℂ => w ^ analyticOrderNatAt f 0) 0 =
        (analyticOrderNatAt f 0 : ℕ∞) := by
      rw [show (fun w : ℂ => w ^ analyticOrderNatAt f 0) = (id : ℂ → ℂ) ^ analyticOrderNatAt f 0
        from rfl, analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_eq_mul, mul_one]
    simp [hpow0]
  · have hpowz : analyticOrderAt (fun w : ℂ => w ^ analyticOrderNatAt f 0) z = 0 :=
      hpowA.analyticOrderAt_eq_zero.2 (pow_ne_zero _ hz0)
    simp [hpowz, card_divisorFiber_eq_analyticOrderNatAt hfan (mem_univ z) hz0]

/-- On `Set.univ`, `hadamardDenom m f` has the exact same divisor as `f`. -/
theorem divisor_hadamardDenom_eq (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (hadamardDenom m f) Set.univ = MeromorphicOn.divisor f Set.univ := by
  ext z
  have hdenA : AnalyticOnNhd ℂ (hadamardDenom m f) Set.univ :=
    (differentiable_hadamardDenom m f h_sum).differentiableOn.analyticOnNhd isOpen_univ
  have hfA : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  rw [divisor_eq_analyticOrderNatAt hdenA (mem_univ z),
    divisor_eq_analyticOrderNatAt hfA (mem_univ z),
    analyticOrderNatAt_hadamardDenom_eq m hf h_sum z]

/-- The Hadamard quotient `f / hadamardDenom m f` has zero divisor on `Set.univ`. -/
theorem divisor_hadamardQuotient_eq_zero (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) Set.univ = 0 := by
  by_cases hnot : ∃ z : ℂ, f z ≠ 0
  · have hden_diff : Differentiable ℂ (hadamardDenom m f) :=
      differentiable_hadamardDenom m f h_sum
    have hf_mero : MeromorphicOn f Set.univ := fun z _ => (hf.analyticAt z).meromorphicAt
    have hden_mero : MeromorphicOn (hadamardDenom m f) Set.univ :=
      fun z _ => (hden_diff.analyticAt z).meromorphicAt
    rcases hnot with ⟨z1, hz1⟩
    have hden1 : hadamardDenom m f z1 ≠ 0 :=
      (hadamardDenom_eq_zero_iff hf ⟨z1, hz1⟩ h_sum).not.mpr hz1
    have hf_nt : ∀ z ∈ Set.univ, meromorphicOrderAt f z ≠ ⊤ :=
      fun z _ => meromorphicOrderAt_ne_top_of_differentiable hf ⟨z1, hz1⟩ z
    have hden_nt : ∀ z ∈ Set.univ, meromorphicOrderAt (hadamardDenom m f) z ≠ ⊤ :=
      fun z _ => meromorphicOrderAt_ne_top_of_differentiable hden_diff ⟨z1, hden1⟩ z
    have hinv_nt : ∀ z ∈ Set.univ, meromorphicOrderAt (hadamardDenom m f)⁻¹ z ≠ ⊤ :=
      fun z hz htop => hden_nt z hz <| by
        rw [meromorphicOrderAt_inv] at htop
        simpa using congrArg Neg.neg htop
    have hdiv_eq : (fun z : ℂ => f z / hadamardDenom m f z) = f * (hadamardDenom m f)⁻¹ := by
      ext z
      exact div_eq_mul_inv _ _
    rw [hdiv_eq, MeromorphicOn.divisor_mul hf_mero hden_mero.inv hf_nt hinv_nt,
      MeromorphicOn.divisor_inv, divisor_hadamardDenom_eq m hf h_sum, add_neg_cancel]
  · push Not at hnot
    have hzero : (fun z : ℂ => f z / hadamardDenom m f z) = fun _ => 0 := by
      ext z
      simp [hnot z]
    rw [hzero, MeromorphicOn.divisor_const]

/-- For a nontrivial entire function `f` whose nonzero divisor indices satisfy canonical-product
summability of genus `m`, there exists an entire zero-free function `H : ℂ → ℂ` with
`f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z` for all `z : ℂ`.
The nontriviality hypothesis `hnot` is essential because `H` is nowhere zero. -/
theorem exists_entire_nonzero_hadamardQuotient (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1))) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z : ℂ,
      f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z := by
  let denom : ℂ → ℂ := hadamardDenom m f
  let q : ℂ → ℂ := fun z => f z / denom z
  have hden_diff : Differentiable ℂ denom := differentiable_hadamardDenom m f h_sum
  have hq_mero : MeromorphicOn q Set.univ := fun z _ =>
    (hf.analyticAt z).meromorphicAt.div (hden_diff.analyticAt z).meromorphicAt
  let H : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hNF : MeromorphicNFOn H Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hdivH : MeromorphicOn.divisor H Set.univ = 0 := by
    rw [show H = toMeromorphicNFOn q Set.univ from rfl,
      MeromorphicOn.divisor_of_toMeromorphicNFOn hq_mero]
    exact divisor_hadamardQuotient_eq_zero m hf h_sum
  have hHA : AnalyticOnNhd ℂ H Set.univ :=
    (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd hNF).1 (by simp [hdivH])
  have hH_diff : Differentiable ℂ H := fun z => (hHA z (mem_univ z)).differentiableAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : denom z1 ≠ 0 := (hadamardDenom_eq_zero_iff hf ⟨z1, hz1⟩ h_sum).not.mpr hz1
  have hqA1 : AnalyticAt ℂ q z1 := (hf.analyticAt z1).div (hden_diff.analyticAt z1) hden1
  have htoEq : toMeromorphicNFAt q z1 = q := toMeromorphicNFAt_eq_self.2 hqA1.meromorphicNFAt
  have hH1 : H z1 = q z1 := by
    rw [show H z1 = toMeromorphicNFOn q Set.univ z1 from rfl,
      toMeromorphicNFOn_eq_toMeromorphicNFAt hq_mero (mem_univ z1), htoEq]
  have hH1_ne : H z1 ≠ 0 := hH1 ▸ div_ne_zero hz1 hden1
  have hH_ne : ∀ z : ℂ, H z ≠ 0 := fun z hHz => by
    have hneTop := analyticOrderAt_ne_top_of_exists_ne_zero hHA isPreconnected_univ
      ⟨z1, mem_univ z1, hH1_ne⟩ (mem_univ z)
    have hdivz : MeromorphicOn.divisor H Set.univ z = 0 := by simp [hdivH]
    rw [divisor_eq_analyticOrderNatAt hHA (mem_univ z)] at hdivz
    have hzero : analyticOrderAt H z = 0 := by
      rw [← Nat.cast_analyticOrderNatAt hneTop]
      exact_mod_cast hdivz
    exact ((hHA z (mem_univ z)).analyticOrderAt_eq_zero.1 hzero) hHz
  have hlocal : f =ᶠ[𝓝 z1] fun z => H z * denom z := by
    have hden_ne : ∀ᶠ z in 𝓝 z1, denom z ≠ 0 :=
      hden_diff.continuous.continuousAt.eventually_ne hden1
    have hH_eq_q : H =ᶠ[𝓝 z1] q := by
      simpa [H, htoEq] using toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hq_mero (mem_univ z1)
    filter_upwards [hden_ne, hH_eq_q] with z hzden hHz
    rw [hHz]
    dsimp only [q]
    field_simp [hzden]
  have hglob : f = fun z => H z * denom z :=
    AnalyticOnNhd.eq_of_eventuallyEq (hf.differentiableOn.analyticOnNhd isOpen_univ)
      (hHA.mul (hden_diff.differentiableOn.analyticOnNhd isOpen_univ)) hlocal
  refine ⟨H, hH_diff, hH_ne, fun z => ?_⟩
  simpa [denom, hadamardDenom_def, mul_assoc] using congrFun hglob z

/-- On any compact annulus `Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁` with `0 < r₁`, the norm
of `divisorCanonicalProduct m f U z / (z - z₀) ^ k` is bounded above. -/
theorem bddAbove_norm_divisorCanonicalProduct_div_pow_annulus (m : ℕ) (f : ℂ → ℂ) {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    BddAbove (norm ∘ (fun z : ℂ => divisorCanonicalProduct m f U z / (z - z₀) ^ k) ''
      (Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁)) := by
  let K : Set ℂ := Metric.closedBall z₀ r₂ \ Metric.ball z₀ r₁
  have hK : IsCompact K := (isCompact_closedBall z₀ r₂).diff Metric.isOpen_ball
  have hcont : ContinuousOn (fun z : ℂ => divisorCanonicalProduct m f U z / (z - z₀) ^ k) K :=
    (differentiable_divisorCanonicalProduct h_sum).continuous.continuousOn.div
      ((continuous_id.sub continuous_const).pow k).continuousOn fun z hz =>
      pow_ne_zero k fun hsub => hz.2 <| by
        rw [sub_eq_zero.mp hsub]
        exact Metric.mem_ball_self hr₁
  rw [Set.image_comp]
  exact (hK.image_of_continuousOn hcont).isBounded.bddAbove_norm

private example :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z : ℂ,
      z * (z - 1) = H z * z ^ analyticOrderNatAt (fun w : ℂ => w * (w - 1)) 0 *
        divisorCanonicalProduct 0 (fun w : ℂ => w * (w - 1)) Set.univ z := by
  let f : ℂ → ℂ := fun w => w * (w - 1)
  have hf : Differentiable ℂ f := differentiable_id.mul (differentiable_id.sub_const 1)
  have hdiv : ∀ z : ℂ, MeromorphicOn.divisor f Set.univ z = if z = 0 ∨ z = 1 then 1 else 0 := by
    intro z
    have hmul : MeromorphicOn.divisor f Set.univ =
        MeromorphicOn.divisor (fun w : ℂ => w) Set.univ +
          MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ :=
      MeromorphicOn.divisor_fun_mul (fun w _ => (analyticAt_id).meromorphicAt)
        (fun w _ => ((analyticAt_id).sub analyticAt_const).meromorphicAt)
        (fun w _ => meromorphicOrderAt_ne_top_of_differentiable
          differentiable_id ⟨1, one_ne_zero⟩ w)
        (fun w _ => meromorphicOrderAt_ne_top_of_differentiable
          (differentiable_id.sub_const 1) ⟨0, by norm_num⟩ w)
    have h0 : MeromorphicOn.divisor (fun w : ℂ => w) Set.univ z = if z = 0 then 1 else 0 := by
      split_ifs with hz
      · subst hz; simpa using MeromorphicOn.divisor_sub_const_self (mem_univ (0 : ℂ))
      · simpa using MeromorphicOn.divisor_sub_const_of_ne (U := Set.univ) hz
    have h1 : MeromorphicOn.divisor (fun w : ℂ => w - 1) Set.univ z = if z = 1 then 1 else 0 := by
      split_ifs with hz
      · subst hz; exact MeromorphicOn.divisor_sub_const_self (mem_univ (1 : ℂ))
      · exact MeromorphicOn.divisor_sub_const_of_ne hz
    rw [congrArg (fun d => d z) hmul, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, h0, h1]
    by_cases hz0 : z = 0 <;> by_cases hz1 : z = 1 <;> simp_all
  have hsum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (0 + 1)) := by
    have hfin : (Set.univ : Set (DivisorZeroIndex₀ f Set.univ)).Finite :=
      (DivisorZeroIndex₀.finite_norm_le f (B := 1) (subset_univ _)).subset fun p _ => by
        have hp : p.val = 1 := by
          simpa [hdiv, p.ne_zero] using p.divisor_ne_zero
        simp [hp]
    have : Finite (DivisorZeroIndex₀ f Set.univ) := Set.finite_univ_iff.mp hfin
    exact Summable.of_finite
  exact exists_entire_nonzero_hadamardQuotient 0 hf ⟨2, by norm_num⟩ hsum

private example :
    hadamardDenom 0 (0 : ℂ → ℂ) 0 = 1 ∧
      ¬ BddAbove (norm ∘ (fun z : ℂ =>
        divisorCanonicalProduct 0 (fun _ : ℂ => (1 : ℂ)) Set.univ z / (z - 0) ^ 1) ''
          (Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) 0)) := by
  refine ⟨?_, ?_⟩
  · have h0 : analyticOrderNatAt (0 : ℂ → ℂ) 0 = 0 := by simp [analyticOrderNatAt]
    simp [hadamardDenom_def, h0]
  · intro ⟨C, hC⟩
    let n : ℕ := Nat.floor (max C 0) + 1
    let z : ℂ := (n : ℂ)⁻¹
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos _
    have hz_mem : z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) 0 := by
      refine ⟨?_, by simp⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ hn_ge1
    have hle := hC ⟨z, hz_mem, rfl⟩
    have hcprod : divisorCanonicalProduct 0 (fun _ : ℂ => (1 : ℂ)) Set.univ z = 1 := by
      have : IsEmpty (DivisorZeroIndex₀ (fun _ : ℂ => (1 : ℂ)) Set.univ) :=
        ⟨fun p => p.divisor_ne_zero (by simp)⟩
      simp [divisorCanonicalProduct_def]
    simp only [Function.comp_apply, hcprod, sub_zero, pow_one, one_div, z,
      Complex.norm_natCast, inv_inv] at hle
    have hlt : C < (n : ℝ) := by
      push_cast [n]
      exact (le_max_left C 0).trans_lt (Nat.lt_floor_add_one (max C 0))
    linarith

end Cslib.ForMathlib.Complex
