/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Logconcave
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment inequalities and isotropic pointwise bounds for 1D log-concave functions

This module establishes the halfline moment inequalities and isotropic 1D pointwise density bounds
for log-concave functions from Lovász–Vempala [LovaszVempala2007] (author-hosted March 2005
version, §5.2).

## Main definitions

* `Cslib.ForMathlib.Convex.moment`: the `n`-th halfline moment `∫ t in Ioi 0, t ^ n * g t`.

## Main results

* `Cslib.ForMathlib.Convex.moment_sq_le`: log-convexity of the moment sequence `M_n(g)` for
  nonnegative `g` ([LovaszVempala2007], Lemma 5.3(a), pp. 14–15).
* `Cslib.ForMathlib.Convex.moment_antitone_sq_le`: log-convexity of the shifted sequence
  `M'_0(g) = g 0`, `M'_n(g) = n * M_{n-1}(g)` for antitone nonnegative `g`
  ([LovaszVempala2007], Lemma 5.3(b), pp. 14–15).
* `Cslib.ForMathlib.Convex.moment_factorial_logconcave`: log-concavity of `M_n(g) / n!` for
  log-concave `g` on `(0, ∞)` ([LovaszVempala2007], Lemma 5.3(c), pp. 15–16).
* `Cslib.ForMathlib.Convex.zero_mul_moment_one_le`: `g 0 * M_1(g) ≤ M_0(g) ^ 2` for log-concave
  `g` on `[0, ∞)` ([LovaszVempala2007], Lemma 5.3(d), pp. 15–16).
* `Cslib.ForMathlib.Convex.le_one_of_isotropic`: `g x ≤ 1` for every mean-zero log-concave
  density with `1 ≤ ∫ x, x ^ 2 * g x` (strengthening [LovaszVempala2007], Lemma 5.5(a), p. 17).
* `Cslib.ForMathlib.Convex.one_div_eight_le_of_isotropic`: `1 / 8 ≤ g 0` for every mean-zero
  log-concave density with `∫ x, x ^ 2 * g x ≤ 1` (strengthening [LovaszVempala2007], Lemma 5.5(b),
  p. 17).

## References

* [LovaszVempala2007] L. Lovász and S. Vempala, *The Geometry of Logconcave Functions and Sampling
  Algorithms*, *Random Structures & Algorithms* 30(3), 307–358, 2007 (author-hosted March 2005
  version, §5.2, pp. 14–17).
-/

public section

open MeasureTheory Real Set Filter Topology Cslib.ForMathlib.Analysis
open scoped ENNReal NNReal Pointwise

namespace Cslib.ForMathlib.Convex

section Moments

/-- The `n`-th halfline moment `∫ t in Set.Ioi 0, t ^ n * g t` of a function `g : ℝ → ℝ`
([LovaszVempala2007], §5.2, p. 14). -/
@[expose] noncomputable def moment (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ n * g t

private theorem integrableOn_pow_mul_exp {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * exp (-γ * t)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := γ)
    (by linarith) one_pos hγ).congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [rpow_natCast, rpow_one]

private theorem moment_const_mul_exp {β γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    moment (fun t => β * exp (-γ * t)) n = β * (n.factorial : ℝ) / γ ^ (n + 1) := by
  have h1 : moment (fun t => β * exp (-γ * t)) n =
      β * ∫ t in Ioi (0 : ℝ), (t : ℝ) ^ (n : ℝ) * exp (-γ * t ^ (1 : ℝ)) := by
    rw [moment, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [rpow_natCast, rpow_one]
    ring
  have hlt : (-1 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h1, integral_rpow_mul_exp_neg_mul_rpow one_pos hlt hγ]
  simp only [div_one, Gamma_nat_eq_factorial]
  rw [show -((n : ℝ) + 1) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_neg hγ.le,
    rpow_natCast]
  ring

private theorem integrableOn_pow_mul_Ioi {g : ℝ → ℝ}
    (hg : IsLogconcave ((Ioi (0 : ℝ)).indicator g)) (hgi : IntegrableOn g (Ioi 0)) (n : ℕ) :
    IntegrableOn (fun t => t ^ n * g t) (Ioi 0) := by
  let g' : ℝ → ℝ := (Ioi (0 : ℝ)).indicator g
  have hgi' : Integrable g' := (integrable_indicator_iff measurableSet_Ioi).2 hgi
  obtain ⟨C, c, _, hc, hdec⟩ := hg.exists_exp_decay hgi'
  refine ((integrableOn_pow_mul_exp hc n).const_mul C).mono'
    ((continuous_pow n).aestronglyMeasurable.mul hgi.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have hnn : 0 ≤ g t := by simpa [g', ht] using hg.nonneg t
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le n) hnn)]
  have hle : g t ≤ C * exp (-c * t) := by
    simpa [g', ht, abs_of_pos ht] using hdec t
  calc t ^ n * g t ≤ t ^ n * (C * exp (-c * t)) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg ht.le n)
    _ = C * (t ^ n * exp (-c * t)) := by ring

private theorem moment_sq_le_on {s : Set ℝ} (hs : MeasurableSet s) {v ρ : ℝ → ℝ}
    (hv : ∀ t ∈ s, 0 ≤ v t) (hρ : ∀ t ∈ s, 0 ≤ ρ t) (n : ℕ)
    (hvm : AEStronglyMeasurable v (volume.restrict s))
    (hn : IntegrableOn (fun t => v t ^ n * ρ t) s)
    (hn2 : IntegrableOn (fun t => v t ^ (n + 2) * ρ t) s) :
    (∫ t in s, v t ^ (n + 1) * ρ t) ^ 2 ≤
      (∫ t in s, v t ^ n * ρ t) * (∫ t in s, v t ^ (n + 2) * ρ t) := by
  have hn1 : IntegrableOn (fun t => v t ^ (n + 1) * ρ t) s := by
    refine ((hn.add hn2).const_mul (2⁻¹ : ℝ)).mono'
      ((hvm.mul hn.aestronglyMeasurable).congr
        (ae_restrict_of_forall_mem hs fun t _ => by
          dsimp only [Pi.mul_apply]
          rw [← mul_assoc, ← pow_succ']))
      (ae_restrict_of_forall_mem hs fun t ht => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hv t ht) _) (hρ t ht))]
    have h2 : 2 * v t ≤ 1 + v t ^ 2 := by nlinarith [sq_nonneg (v t - 1)]
    have hmul := mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg (hv t ht) n) (hρ t ht))
    dsimp only [Pi.mul_apply, Pi.add_apply]
    linarith [show (1 + v t ^ 2) * (v t ^ n * ρ t) = v t ^ n * ρ t + v t ^ (n + 2) * ρ t by ring,
      show 2 * v t * (v t ^ n * ρ t) = 2 * (v t ^ (n + 1) * ρ t) by ring]
  let A := ∫ t in s, v t ^ n * ρ t
  let B := ∫ t in s, v t ^ (n + 1) * ρ t
  let C := ∫ t in s, v t ^ (n + 2) * ρ t
  have hquad (x : ℝ) : 0 ≤ x ^ 2 * A + 2 * x * B + C := by
    have hid (t : ℝ) : (v t + x) ^ 2 * (v t ^ n * ρ t) =
        x ^ 2 * (v t ^ n * ρ t) + 2 * x * (v t ^ (n + 1) * ρ t) + v t ^ (n + 2) * ρ t := by
      simp only [pow_succ]
      ring
    have hnn : 0 ≤ ∫ t in s, (x ^ 2 * (v t ^ n * ρ t) + 2 * x * (v t ^ (n + 1) * ρ t)) +
        v t ^ (n + 2) * ρ t := by
      refine setIntegral_nonneg hs fun t ht => ?_
      have hsq : 0 ≤ (v t + x) ^ 2 * (v t ^ n * ρ t) :=
        mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg (hv t ht) n) (hρ t ht))
      linarith [hid t]
    have h12 : IntegrableOn (fun t => x ^ 2 * (v t ^ n * ρ t) + 2 * x * (v t ^ (n + 1) * ρ t)) s :=
      (hn.const_mul (x ^ 2)).add (hn1.const_mul (2 * x))
    rw [integral_add h12 hn2, integral_add (hn.const_mul (x ^ 2)) (hn1.const_mul (2 * x)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA : 0 ≤ A := setIntegral_nonneg hs fun t ht => mul_nonneg (pow_nonneg (hv t ht) n) (hρ t ht)
  rcases hA.eq_or_lt with hA0 | hApos
  · have hq (x : ℝ) : 0 ≤ 2 * x * B + C := by
      have := hquad x
      rw [← hA0] at this
      linarith
    by_contra hlt
    push Not at hlt
    have hBne : B ≠ 0 := fun h0 => by
      change A * C < B ^ 2 at hlt
      rw [h0, ← hA0] at hlt
      norm_num at hlt
    have hval := hq (-(C + 1) / (2 * B))
    have hid : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
      field_simp
      ring
    linarith
  · have hq := hquad (-B / A)
    have hid : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp
      ring
    rw [hid, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- The moment sequence `n ↦ moment g n` of a nonnegative function on `(0, ∞)` is log-convex:
`moment g (n + 1) ^ 2 ≤ moment g n * moment g (n + 2)`
([LovaszVempala2007], Lemma 5.3(a), pp. 14–15). -/
theorem moment_sq_le {g : ℝ → ℝ} (n : ℕ) (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    (hn : IntegrableOn (fun t => t ^ n * g t) (Ioi 0))
    (hn2 : IntegrableOn (fun t => t ^ (n + 2) * g t) (Ioi 0)) :
    moment g (n + 1) ^ 2 ≤ moment g n * moment g (n + 2) :=
  moment_sq_le_on measurableSet_Ioi (fun _ ht => ht.le) hnn n
    continuous_id.aestronglyMeasurable hn hn2

private theorem antitone_integrableOn_pow_mul {g : ℝ → ℝ}
    (hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hant : AntitoneOn g (Ici 0)) {m k : ℕ}
    (hint : IntegrableOn (fun t => t ^ m * g t) (Ioi 0)) (hk : k ≤ m) :
    IntegrableOn (fun t => t ^ k * g t) (Ioi 0) := by
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    have hpow : AEStronglyMeasurable (fun t : ℝ => (t ^ m)⁻¹) (volume.restrict (Ioi 0)) :=
      (continuous_pow m).measurable.inv.aestronglyMeasurable
    refine (hpow.mul hint.aestronglyMeasurable).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have htp : t ^ m ≠ 0 := (pow_pos ht m).ne'
    simp [htp]
  have hioc : IntegrableOn (fun t : ℝ => (Ioc (0 : ℝ) 1).indicator (fun _ => g 0) t) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))).integrableOn
  refine (hioc.add hint).mono' ((continuous_pow k).aestronglyMeasurable.mul hgm)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have hgt := hnn t ht.le
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.le k) hgt)]
  dsimp only [Pi.add_apply]
  by_cases ht1 : t ≤ 1
  · have hle : t ^ k * g t ≤ g 0 := by
      simpa using mul_le_mul (pow_le_one₀ ht.le ht1)
        (hant (mem_Ici.2 le_rfl) ht.le ht.le) hgt zero_le_one
    have hm_nn : 0 ≤ t ^ m * g t := mul_nonneg (pow_nonneg ht.le m) hgt
    rw [indicator_of_mem (mem_Ioc.2 ⟨ht, ht1⟩)]
    linarith
  · push Not at ht1
    have hle : t ^ k * g t ≤ t ^ m * g t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht1.le hk) hgt
    rw [indicator_of_notMem fun h => ht1.not_ge (mem_Ioc.1 h).2]
    linarith

private theorem antitone_superlevel_ae {g : ℝ → ℝ} (hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t)
    (hant : AntitoneOn g (Ici 0)) (hint : IntegrableOn g (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    let S : Set ℝ := {t ∈ Ioi (0 : ℝ) | y < g t}
    let R : ℝ := volume.real S
    R = sSup S ∧ S =ᵐ[volume] Ioc 0 R := by
  intro S R
  have hbdd : BddAbove S := by
    refine ⟨(∫ t in Ioi (0 : ℝ), g t) / y + 1, fun t ht => ?_⟩
    have hsub : Ioc 0 t ⊆ S := fun u hu =>
      ⟨hu.1, lt_of_lt_of_le ht.2 (hant hu.1.le ht.1.le hu.2)⟩
    have h1 : y * t ≤ ∫ u in Ioc 0 t, g u := by
      have hconst : ∫ _ in Ioc 0 t, y = y * t := by
        simp [Real.volume_real_Ioc_of_le ht.1.le, mul_comm]
      rw [← hconst]
      exact setIntegral_mono_on integrableOn_const (hint.mono_set fun _ hu => hu.1)
        measurableSet_Ioc fun _ hu => (hsub hu).2.le
    have h2 : ∫ u in Ioc 0 t, g u ≤ ∫ u in Ioi (0 : ℝ), g u :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
        (ae_of_all _ fun _ hu => hu.1)
    have hyt : t ≤ (∫ u in Ioi (0 : ℝ), g u) / y := (le_div_iff₀ hy).2 (by linarith)
    linarith
  have h1 : Ioo 0 (sSup S) ⊆ S := fun t ht => by
    obtain ⟨u, hu, htu⟩ := (lt_csSup_iff hbdd (by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty.1 hem, Real.sSup_empty] at ht
      linarith [ht.1, ht.2])).1 ht.2
    exact ⟨ht.1, lt_of_lt_of_le hu.2 (hant ht.1.le hu.1.le htu.le)⟩
  have h2 : S ⊆ Ioc 0 (sSup S) := fun t ht => ⟨ht.1, le_csSup hbdd ht⟩
  have hvol : volume S = ENNReal.ofReal (sSup S) := le_antisymm
    ((measure_mono h2).trans_eq (by rw [Real.volume_Ioc, sub_zero]))
    ((le_of_eq (by rw [Real.volume_Ioo, sub_zero])).trans (measure_mono h1))
  have hR : R = sSup S := by
    dsimp only [R]
    rw [measureReal_def, hvol,
      ENNReal.toReal_ofReal (Real.sSup_nonneg (s := S) fun _ ht => (mem_Ioi.1 ht.1).le)]
  refine ⟨hR, ae_iff.2 (measure_mono_null ?_ (measure_singleton (sSup S)))⟩
  rw [hR]
  intro t ht
  by_cases hmem : t ∈ S
  · exact absurd (h2 hmem) (by simpa [hmem] using ht)
  · simp only [mem_ofPred_eq, hmem, false_iff, not_not] at ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact absurd (h1 ⟨ht.1, hlt⟩) hmem
    · rfl

private theorem antitone_swap_lintegral {g : ℝ → ℝ}
    (hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hant : AntitoneOn g (Ici 0))
    (hint0 : IntegrableOn g (Ioi 0)) {j : ℕ}
    (hintj : IntegrableOn (fun t => t ^ j * g t) (Ioi 0)) :
    let R : ℝ → ℝ := fun y => volume.real {t ∈ Ioi (0 : ℝ) | y < g t}
    ENNReal.ofReal (moment g j) =
      ∫⁻ y in Ioo 0 (g 0), ENNReal.ofReal (R y ^ (j + 1) / (j + 1 : ℝ)) := by
  intro R
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioo (0 : ℝ) (g 0))
  have hs : NullMeasurableSet {p : ℝ × ℝ | p.2 < g p.1} (μ.prod ν) :=
    nullMeasurableSet_lt measurable_snd.aemeasurable
      (hint0.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  let F : ℝ → ℝ → ℝ≥0∞ := fun t y => if y < g t then ENNReal.ofReal (t ^ j) else 0
  have hFmeas : AEMeasurable (Function.uncurry F) (μ.prod ν) :=
    (((continuous_pow j).measurable.comp measurable_fst).ennreal_ofReal.aemeasurable.indicator₀
      hs).congr (ae_of_all _ fun p => by
        by_cases hp : p.2 < g p.1
        · simp only [F, Function.uncurry,
            indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < g p.1} from hp),
            Function.comp_apply, hp, ↓reduceIte]
        · simp only [F, Function.uncurry,
            indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < g p.1} from hp), hp, ↓reduceIte])
  have hswap := lintegral_lintegral_swap hFmeas
  have hlhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y in Ioo 0 (g 0), F t y = ENNReal.ofReal (moment g j) := by
    rw [moment, ofReal_integral_eq_lintegral_ofReal hintj
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (pow_nonneg ht.le j) (hnn t ht.le))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hgt1 : g t ≤ g 0 := hant (mem_Ici.2 le_rfl) ht.le ht.le
    have hind : ∫⁻ y in Ioo 0 (g 0), F t y = ∫⁻ _ in Ioo 0 (g t), ENNReal.ofReal (t ^ j) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1
      ext y
      by_cases hy0 : 0 < y <;> by_cases hyg : y < g t <;> by_cases hy1 : y < g 0 <;>
        simp only [F, indicator_apply, mem_Ioo, hy0, hyg, hy1, true_and, false_and, ↓reduceIte]
      exact absurd (hyg.trans_le hgt1) hy1
    rw [hind, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (pow_nonneg ht.le j)]
  rw [← hlhs, hswap]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  obtain ⟨_, hSae⟩ := antitone_superlevel_ae (fun t ht => hnn t ht.le) hant hint0 hy.1
  let S : Set ℝ := {t ∈ Ioi (0 : ℝ) | y < g t}
  have hS_meas : NullMeasurableSet S volume :=
    (measurableSet_Ioc.nullMeasurableSet).congr hSae.symm
  have hind : ∫⁻ t in Ioi (0 : ℝ), F t y = ∫⁻ t in S, ENNReal.ofReal (t ^ j) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator₀ hS_meas]
    congr 1
    ext t
    by_cases ht0 : 0 < t <;> by_cases hyt : y < g t <;> simp [F, S, ht0, hyt]
  rw [hind, setLIntegral_congr hSae,
    ← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow j).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => pow_nonneg ht.1.le j),
    ← intervalIntegral.integral_of_le measureReal_nonneg, integral_pow,
    zero_pow (Nat.succ_ne_zero j), sub_zero]

private theorem moment_eq_layercake_antitone {g : ℝ → ℝ}
    (hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hant : AntitoneOn g (Ici 0))
    (hint0 : IntegrableOn g (Ioi 0)) {j : ℕ}
    (hintj : IntegrableOn (fun t => t ^ j * g t) (Ioi 0)) :
    let R : ℝ → ℝ := fun y => volume.real {t ∈ Ioi (0 : ℝ) | y < g t}
    (j + 1 : ℝ) * moment g j = ∫ y in Ioo 0 (g 0), R y ^ (j + 1) ∧
      IntegrableOn (fun y => R y ^ (j + 1)) (Ioo 0 (g 0)) := by
  intro R
  have hRm : Measurable R := Measurable.ennreal_toReal
    (Antitone.measurable fun _ _ hy => measure_mono fun _ ht => ⟨ht.1, lt_of_le_of_lt hy ht.2⟩)
  have hconst : (j + 1 : ℝ) ≠ 0 := by positivity
  have heq : ∫⁻ y in Ioo 0 (g 0), ENNReal.ofReal (R y ^ (j + 1)) =
      ENNReal.ofReal ((j + 1 : ℝ) * moment g j) := by
    calc ∫⁻ y in Ioo 0 (g 0), ENNReal.ofReal (R y ^ (j + 1))
        = ∫⁻ y in Ioo 0 (g 0), ENNReal.ofReal (j + 1 : ℝ) *
            ENNReal.ofReal (R y ^ (j + 1) / (j + 1 : ℝ)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ hconst]
      _ = ENNReal.ofReal (j + 1 : ℝ) *
            ∫⁻ y in Ioo 0 (g 0), ENNReal.ofReal (R y ^ (j + 1) / (j + 1 : ℝ)) :=
          lintegral_const_mul _ ((hRm.pow_const _).div_const _).ennreal_ofReal
      _ = ENNReal.ofReal (j + 1 : ℝ) * ENNReal.ofReal (moment g j) := by
          rw [← antitone_swap_lintegral hnn hant hint0 hintj]
      _ = ENNReal.ofReal ((j + 1 : ℝ) * moment g j) := (ENNReal.ofReal_mul (by positivity)).symm
  have hRint : IntegrableOn (fun y => R y ^ (j + 1)) (Ioo 0 (g 0)) :=
    ⟨(hRm.pow_const (j + 1)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ =>
        pow_nonneg measureReal_nonneg _)).2 (heq ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨?_, hRint⟩
  have hm_nn : 0 ≤ moment g j := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (pow_nonneg ht.le j) (hnn t ht.le)
  have hR_nn : 0 ≤ ∫ y in Ioo 0 (g 0), R y ^ (j + 1) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => pow_nonneg measureReal_nonneg _
  rw [← ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) hm_nn) hR_nn,
    ofReal_integral_eq_lintegral_ofReal hRint (.of_forall fun _ => pow_nonneg measureReal_nonneg _)]
  exact heq.symm

/-- For a nonnegative antitone function `g` on `[0, ∞)`, the shifted moment sequence
`M'_0(g) = g 0`, `M'_n(g) = n * moment g (n - 1)` (`n ≥ 1`) is log-convex
([LovaszVempala2007], Lemma 5.3(b), pp. 14–15). -/
theorem moment_antitone_sq_le {g : ℝ → ℝ} (n : ℕ)
    (hnn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hant : AntitoneOn g (Ici 0))
    (hint : IntegrableOn (fun t => t ^ (n + 1) * g t) (Ioi 0)) :
    let m : ℕ → ℝ := fun k => match k with | 0 => g 0 | j + 1 => (j + 1 : ℝ) * moment g j
    m (n + 1) ^ 2 ≤ m n * m (n + 2) := by
  intro m
  rcases (hnn 0 (mem_Ici.2 le_rfl)).eq_or_lt with hg0 | hg0_pos
  · have hg_zero : ∀ t ∈ Ici (0 : ℝ), g t = 0 := fun t ht =>
      le_antisymm (hg0 ▸ hant (mem_Ici.2 le_rfl) ht ht) (hnn t ht)
    have hm_zero (j : ℕ) : moment g j = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht => by simp [hg_zero t ht.le]
    cases n <;> simp [m, ← hg0, hm_zero]
  have hint0 : IntegrableOn g (Ioi 0) := by
    simpa using antitone_integrableOn_pow_mul hnn hant hint (Nat.zero_le _)
  let R : ℝ → ℝ := fun y => volume.real {t ∈ Ioi (0 : ℝ) | y < g t}
  have hRm : AEStronglyMeasurable R (volume.restrict (Ioo 0 (g 0))) :=
    (Measurable.ennreal_toReal (Antitone.measurable
      (f := fun y : ℝ => volume {t ∈ Ioi (0 : ℝ) | y < g t})
      fun _ _ hy => measure_mono fun _ ht => ⟨ht.1, lt_of_le_of_lt hy ht.2⟩)).aestronglyMeasurable
  have hmk (k : ℕ) (hk : k ≤ n + 2) :
      m k = ∫ y in Ioo 0 (g 0), R y ^ k * 1 ∧
        IntegrableOn (fun y => R y ^ k * 1) (Ioo 0 (g 0)) := by
    cases k with
    | zero =>
      simp only [m, pow_zero, mul_one]
      refine ⟨?_, integrableOn_const⟩
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hg0_pos.le,
        sub_zero]
    | succ j =>
      have hj : j ≤ n + 1 := Nat.le_of_succ_le_succ hk
      have hintj := antitone_integrableOn_pow_mul hnn hant hint hj
      obtain ⟨heq, hintR⟩ := moment_eq_layercake_antitone hnn hant hint0 hintj
      simpa only [m, mul_one] using And.intro heq hintR
  have hsq := moment_sq_le_on measurableSet_Ioo (fun _ _ => measureReal_nonneg)
    (fun _ _ => zero_le_one) n hRm (hmk n (by omega)).2 (hmk (n + 2) le_rfl).2
  rwa [← (hmk n (by omega)).1, ← (hmk (n + 1) (by omega)).1, ← (hmk (n + 2) le_rfl).1] at hsq

private theorem ratio_superlevel_convex {g : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hg : IsLogconcave (s.indicator g)) {β γ : ℝ} (hβ : 0 < β) :
    Convex ℝ (s ∩ {t | β * exp (-γ * t) ≤ g t}) := by
  have hexp : IsLogconcave (fun t : ℝ => β⁻¹ * exp (γ * t)) := by
    have hconc : ConcaveOn ℝ univ (fun t : ℝ => γ * t) :=
      (LinearMap.mul ℝ ℝ γ).concaveOn convex_univ
    simpa using (isLogconcave_indicator_exp hconc).const_mul (inv_pos.2 hβ).le
  have hconv := (hexp.mul hg).convex_superlevel 1
  have heq : s ∩ {t | β * exp (-γ * t) ≤ g t} =
      s ∩ {t | 1 ≤ (β⁻¹ * exp (γ * t)) * s.indicator g t} := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hts, hle⟩ => ⟨hts, ?_⟩, fun ⟨hts, hle⟩ => ⟨hts, ?_⟩⟩
    · rw [indicator_of_mem hts, mul_comm β⁻¹ (exp (γ * t)), mul_assoc]
      calc (1 : ℝ) = (exp (γ * t) * exp (-γ * t)) * (β⁻¹ * β) := by
            rw [← exp_add, neg_mul, add_neg_cancel, exp_zero, inv_mul_cancel₀ hβ.ne', mul_one]
        _ = exp (γ * t) * (β⁻¹ * (β * exp (-γ * t))) := by ring
        _ ≤ exp (γ * t) * (β⁻¹ * g t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (inv_pos.2 hβ).le)
              (exp_pos _).le
    · rw [indicator_of_mem hts] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hβ (exp_pos (-γ * t))).le
      calc β * exp (-γ * t) = (β * exp (-γ * t)) * 1 := (mul_one _).symm
        _ ≤ (β * exp (-γ * t)) * (β⁻¹ * exp (γ * t) * g t) := hmul
        _ = (β * β⁻¹) * (exp (-γ * t) * exp (γ * t)) * g t := by ring
        _ = g t := by
            rw [mul_inv_cancel₀ hβ.ne', ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one,
              one_mul]
  rw [heq]
  exact hs.inter hconv

private theorem integral_Ioi_pow_mul_diff_exp {g : ℝ → ℝ} (n : ℕ) {β γ : ℝ} (hγ : 0 < γ)
    (hint : IntegrableOn (fun t => t ^ n * g t) (Ioi 0)) :
    IntegrableOn (fun t => t ^ n * (β * exp (-γ * t) - g t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ n * (β * exp (-γ * t) - g t) =
        moment (fun t => β * exp (-γ * t)) n - moment g n := by
  have hinh : IntegrableOn (fun t => t ^ n * (β * exp (-γ * t))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp hγ n).const_mul β)
      (fun t _ => by ring) measurableSet_Ioi
  have hsub : (fun t => t ^ n * (β * exp (-γ * t) - g t)) =
      (fun t => t ^ n * (β * exp (-γ * t))) - (fun t => t ^ n * g t) := by
    ext t
    simp [mul_sub]
  refine ⟨hsub ▸ hinh.sub hint, ?_⟩
  simp_rw [mul_sub]
  exact integral_sub hinh hint

private theorem moment_le_of_unbounded_ratio {g : ℝ → ℝ} {n : ℕ} {β γ : ℝ} (hγ : 0 < γ)
    (hint0 : IntegrableOn (fun t => t ^ n * g t) (Ioi 0))
    (hint2 : IntegrableOn (fun t => t ^ (n + 2) * g t) (Ioi 0))
    (hhn : moment (fun t => β * exp (-γ * t)) n = moment g n)
    (hhn2 : moment (fun t => β * exp (-γ * t)) (n + 2) = moment g (n + 2))
    (hAconv : Convex ℝ (Ioi (0 : ℝ) ∩ {t | β * exp (-γ * t) ≤ g t}))
    (hUnbdd : ¬ BddAbove (Ioi (0 : ℝ) ∩ {t | β * exp (-γ * t) ≤ g t})) :
    moment (fun t => β * exp (-γ * t)) (n + 1) ≤ moment g (n + 1) := by
  let h := fun t : ℝ => β * exp (-γ * t)
  let A := Ioi (0 : ℝ) ∩ {t | h t ≤ g t}
  have hAne : A.Nonempty := by
    by_contra hem
    change ¬ BddAbove A at hUnbdd
    exact hUnbdd (Set.not_nonempty_iff_eq_empty.1 hem ▸ bddAbove_empty)
  have hAbdd_below : BddBelow A := ⟨0, fun _ ht => ht.1.le⟩
  let a := sInf A
  have ha_nn : 0 ≤ a := le_csInf hAne fun _ hm => hm.1.le
  obtain ⟨hdn, heqn⟩ := integral_Ioi_pow_mul_diff_exp n hγ hint0 (β := β)
  obtain ⟨hd2, heq2⟩ := integral_Ioi_pow_mul_diff_exp (n + 2) hγ hint2 (β := β)
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (t ^ 2 - a ^ 2) * t ^ n * (g t - h t) := fun t ht => by
    rcases lt_or_ge t a with hta | hta
    · have hlt : g t < h t := by
        by_contra hge
        exact hta.not_ge (csInf_le hAbdd_below ⟨ht, not_lt.1 hge⟩)
      have hsq : t ^ 2 - a ^ 2 ≤ 0 := by nlinarith [mem_Ioi.1 ht]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg hsq (pow_nonneg ht.le n)) (sub_nonpos.2 hlt.le)
    · rcases hta.eq_or_lt with rfl | hta_lt
      · simp
      · obtain ⟨x, hx, hxa⟩ := (csInf_lt_iff hAbdd_below hAne).1 hta_lt
        have hy : ∃ y ∈ A, t < y := by
          by_contra hno
          push Not at hno
          exact hUnbdd ⟨t, fun y hy => hno y hy⟩
        obtain ⟨y, hy, hty⟩ := hy
        have hmem := hAconv.ordConnected.out hx hy ⟨hxa.le, hty.le⟩
        have hsq : 0 ≤ t ^ 2 - a ^ 2 := by nlinarith
        exact mul_nonneg (mul_nonneg hsq (pow_nonneg ht.le n)) (sub_nonneg.2 hmem.2)
  have hid (t : ℝ) : (t ^ 2 - a ^ 2) * t ^ n * (g t - h t) =
      -(t ^ (n + 2) * (β * exp (-γ * t) - g t)) + a ^ 2 * (t ^ n * (β * exp (-γ * t) - g t)) := by
    dsimp only [h]
    simp only [pow_add]
    ring
  have hint_diff : IntegrableOn (fun t => (t ^ 2 - a ^ 2) * t ^ n * (g t - h t)) (Ioi 0) :=
    (hd2.neg.add (hdn.const_mul _)).congr_fun (fun t _ => (hid t).symm) measurableSet_Ioi
  have hint_zero : ∫ t in Ioi (0 : ℝ), (t ^ 2 - a ^ 2) * t ^ n * (g t - h t) = 0 := by
    have hd2' : IntegrableOn (fun t => -(t ^ (n + 2) * (β * exp (-γ * t) - g t))) (Ioi 0) :=
      hd2.neg
    have hdn' : IntegrableOn (fun t => a ^ 2 * (t ^ n * (β * exp (-γ * t) - g t))) (Ioi 0) :=
      hdn.const_mul _
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hid t,
      integral_add hd2' hdn', integral_neg, integral_const_mul, heq2,
      heqn, hhn2, hhn]
    ring
  have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hpos) hint_diff).1 hint_zero
  have hne : ∀ᵐ t ∂volume.restrict (Ioi 0), t ≠ a :=
    ae_restrict_of_ae (ae_iff.2 (by simp [measure_singleton a]))
  have hae_gh : g =ᵐ[volume.restrict (Ioi 0)] h := by
    filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi, hne] with t ht ht0 hta
    have hsq_ne : t ^ 2 - a ^ 2 ≠ 0 := by
      have : t ^ 2 - a ^ 2 = (t - a) * (t + a) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.2 hta) (by linarith [mem_Ioi.1 ht0])
    have hsub : g t - h t = 0 :=
      (mul_eq_zero.1 ht).resolve_left (mul_ne_zero hsq_ne (pow_pos ht0 n).ne')
    linarith
  have hm_eq : moment g (n + 1) = moment h (n + 1) :=
    integral_congr_ae (hae_gh.mono fun t ht => by dsimp only; rw [ht])
  exact hm_eq.ge

private theorem moment_le_matched_exp {g : ℝ → ℝ} {n : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hg : IsLogconcave ((Ioi (0 : ℝ)).indicator g))
    (hint0 : IntegrableOn (fun t => t ^ n * g t) (Ioi 0))
    (hint1 : IntegrableOn (fun t => t ^ (n + 1) * g t) (Ioi 0))
    (hint2 : IntegrableOn (fun t => t ^ (n + 2) * g t) (Ioi 0))
    (hhn : moment (fun t => β * exp (-γ * t)) n = moment g n)
    (hhn2 : moment (fun t => β * exp (-γ * t)) (n + 2) = moment g (n + 2)) :
    moment (fun t => β * exp (-γ * t)) (n + 1) ≤ moment g (n + 1) := by
  let h : ℝ → ℝ := fun t => β * exp (-γ * t)
  let A : Set ℝ := Ioi (0 : ℝ) ∩ {t | h t ≤ g t}
  have hAconv : Convex ℝ A := ratio_superlevel_convex (convex_Ioi 0) hg hβ
  have h_quad (a b : ℝ) (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (t - a) * (t - b) * (h t - g t))
      (hab : 0 < a + b) : moment h (n + 1) ≤ moment g (n + 1) := by
    obtain ⟨hd0, heq0⟩ := integral_Ioi_pow_mul_diff_exp n hγ hint0 (β := β)
    obtain ⟨hd1, heq1⟩ := integral_Ioi_pow_mul_diff_exp (n + 1) hγ hint1 (β := β)
    obtain ⟨hd2, heq2⟩ := integral_Ioi_pow_mul_diff_exp (n + 2) hγ hint2 (β := β)
    have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), (t - a) * (t - b) * t ^ n * (h t - g t) :=
      setIntegral_nonneg measurableSet_Ioi fun t ht =>
        (mul_nonneg (hpos t ht) (pow_nonneg ht.le n)).trans_eq (by ring)
    have hid (t : ℝ) : (t - a) * (t - b) * t ^ n * (h t - g t) =
        t ^ (n + 2) * (β * exp (-γ * t) - g t) +
          -(a + b) * (t ^ (n + 1) * (β * exp (-γ * t) - g t)) +
          (a * b) * (t ^ n * (β * exp (-γ * t) - g t)) := by
      dsimp only [h]
      simp only [pow_add, pow_one]
      ring
    have h21 : IntegrableOn (fun t => t ^ (n + 2) * (β * exp (-γ * t) - g t) +
        -(a + b) * (t ^ (n + 1) * (β * exp (-γ * t) - g t))) (Ioi 0) :=
      hd2.add (hd1.const_mul _)
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hid t,
      integral_add h21 (hd0.const_mul _),
      integral_add hd2 (hd1.const_mul _), integral_const_mul, integral_const_mul,
      heq2, heq1, heq0] at h0
    simp only [hhn2, hhn, sub_self, mul_zero, add_zero, zero_add] at h0
    nlinarith
  by_cases hAbdd : BddAbove A
  · by_cases hAne : A.Nonempty
    · have hAbdd_below : BddBelow A := ⟨0, fun _ ht => ht.1.le⟩
      let a := sInf A
      let b := sSup A
      have ⟨t₀, ht₀⟩ := hAne
      have hab_le : a ≤ b := (csInf_le hAbdd_below ht₀).trans (le_csSup hAbdd ht₀)
      have ha_nn : 0 ≤ a := le_csInf hAne fun _ ht => ht.1.le
      have hb_pos : 0 < b := lt_of_lt_of_le ht₀.1 (le_csSup hAbdd ht₀)
      refine h_quad a b (fun t ht => ?_) (by linarith)
      rcases lt_trichotomy t a with hta | rfl | hta
      · have hlt : g t < h t := by
          by_contra hge
          exact hta.not_ge (csInf_le hAbdd_below ⟨ht, not_lt.1 hge⟩)
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (sub_pos.2 hlt).le
      · simp
      · rcases lt_trichotomy t b with htb | rfl | htb
        · obtain ⟨x, hx, hxa⟩ := (csInf_lt_iff hAbdd_below hAne).1 hta
          obtain ⟨y, hy, hby⟩ := (lt_csSup_iff hAbdd hAne).1 htb
          have hmem := hAconv.ordConnected.out hx hy ⟨hxa.le, hby.le⟩
          exact mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (sub_nonpos.2 hmem.2)
        · simp
        · have hlt : g t < h t := by
            by_contra hge
            exact htb.not_ge (le_csSup hAbdd ⟨ht, not_lt.1 hge⟩)
          exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_pos.2 hlt).le
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      refine h_quad 1 1 (fun t ht => ?_) (by norm_num)
      have hlt : g t < h t := by
        by_contra hge
        have hmem : t ∈ A := ⟨ht, not_lt.1 hge⟩
        simp [hAne] at hmem
      exact mul_nonneg (mul_self_nonneg (t - 1)) (sub_pos.2 hlt).le
  · exact moment_le_of_unbounded_ratio hγ hint0 hint2 hhn hhn2 hAconv hAbdd

/-- For a log-concave function `g` on `(0, ∞)` integrable on `(0, ∞)`, the sequence
`n ↦ moment g n / n!` is log-concave:
`(n + 1) * moment g n * moment g (n + 2) ≤ (n + 2) * moment g (n + 1) ^ 2`
([LovaszVempala2007], Lemma 5.3(c), pp. 15–16). -/
theorem moment_factorial_logconcave {g : ℝ → ℝ} (n : ℕ)
    (hg : IsLogconcave ((Ioi (0 : ℝ)).indicator g)) (hgi : IntegrableOn g (Ioi 0)) :
    (n + 1 : ℝ) * moment g n * moment g (n + 2) ≤ (n + 2 : ℝ) * moment g (n + 1) ^ 2 := by
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht => by simpa [ht] using hg.nonneg t
  have hint (k : ℕ) : IntegrableOn (fun t => t ^ k * g t) (Ioi 0) :=
    integrableOn_pow_mul_Ioi hg hgi k
  have hm_nn (k : ℕ) : 0 ≤ moment g k :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (pow_nonneg ht.le k) (hnn t ht)
  rcases (hm_nn n).eq_or_lt with hn0 | hn_pos
  · have hae : g =ᵐ[volume.restrict (Ioi 0)] 0 := by
      have hae' := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg (pow_nonneg ht.le n) (hnn t ht)) (hint n)).1 hn0.symm
      filter_upwards [hae', ae_restrict_mem measurableSet_Ioi] with t ht ht0
      exact (mul_eq_zero.1 ht).resolve_left (pow_pos ht0 n).ne'
    have hm2 : moment g (n + 2) = 0 := integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
    rw [← hn0, hm2]
    simp only [mul_zero]
    positivity
  rcases (hm_nn (n + 2)).eq_or_lt with hn20 | hn2_pos
  · rw [← hn20, mul_zero]
    positivity
  let γ : ℝ := √((n + 2 : ℝ) * (n + 1 : ℝ) * moment g n / moment g (n + 2))
  have hγ : 0 < γ := sqrt_pos.2 (by positivity)
  let β : ℝ := moment g n * γ ^ (n + 1) / (n.factorial : ℝ)
  have hβ : 0 < β :=
    div_pos (mul_pos hn_pos (pow_pos hγ _)) (Nat.cast_pos.2 (Nat.factorial_pos n))
  let h : ℝ → ℝ := fun t => β * exp (-γ * t)
  have hγ2 : γ ^ 2 = (n + 2 : ℝ) * (n + 1 : ℝ) * moment g n / moment g (n + 2) :=
    sq_sqrt (by positivity)
  have hhn : moment h n = moment g n := by
    rw [moment_const_mul_exp hγ n]
    dsimp only [β]
    field_simp
  have hhn2 : moment h (n + 2) = moment g (n + 2) := by
    rw [moment_const_mul_exp hγ (n + 2)]
    have hfac : ((n + 2).factorial : ℝ) = (n + 2 : ℝ) * (n + 1 : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    dsimp only [β]
    rw [hfac, show γ ^ (n + 2 + 1) = γ ^ (n + 1) * γ ^ 2 by ring, hγ2]
    field_simp
  have hhn1 : moment h (n + 1) =
      √(((n + 1 : ℝ) / (n + 2 : ℝ)) * moment g n * moment g (n + 2)) := by
    rw [moment_const_mul_exp hγ (n + 1)]
    have hfac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    dsimp only [β]
    rw [hfac, show γ ^ (n + 1 + 1) = γ ^ (n + 1) * γ by ring]
    have hdiv : (moment g n * γ ^ (n + 1) / (n.factorial : ℝ)) *
        ((n + 1 : ℝ) * (n.factorial : ℝ)) / (γ ^ (n + 1) * γ) =
        moment g n * (n + 1 : ℝ) / γ := by
      field_simp
    have hsq : (moment g n * (n + 1 : ℝ) / γ) ^ 2 =
        ((n + 1 : ℝ) / (n + 2 : ℝ)) * moment g n * moment g (n + 2) := by
      rw [div_pow, hγ2]
      field_simp
    rw [hdiv, ← hsq, sqrt_sq (by positivity)]
  have hle := moment_le_matched_exp hβ hγ hg (hint n) (hint (n + 1)) (hint (n + 2)) hhn hhn2
  have hsq := pow_le_pow_left₀ (by rw [hhn1]; positivity) hle 2
  rw [hhn1, sq_sqrt (by positivity)] at hsq
  have hpos : (0 : ℝ) < n + 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpos] at hsq
  linarith

private theorem isLogconcave_Ioi_of_Ici {g : ℝ → ℝ}
    (hg : IsLogconcave ((Ici (0 : ℝ)).indicator g)) :
    IsLogconcave ((Ioi (0 : ℝ)).indicator g) := by
  simpa only [Set.indicator_indicator, Set.inter_eq_left.2 Ioi_subset_Ici_self] using
    hg.indicator (convex_Ioi 0)

/-- For a log-concave function `g` on `[0, ∞)` integrable on `(0, ∞)`,
`g 0 * moment g 1 ≤ moment g 0 ^ 2` ([LovaszVempala2007], Lemma 5.3(d), pp. 15–16). -/
theorem zero_mul_moment_one_le {g : ℝ → ℝ}
    (hg : IsLogconcave ((Ici (0 : ℝ)).indicator g)) (hgi : IntegrableOn g (Ioi 0)) :
    g 0 * moment g 1 ≤ moment g 0 ^ 2 := by
  have hg_oi : IsLogconcave ((Ioi (0 : ℝ)).indicator g) := isLogconcave_Ioi_of_Ici hg
  have hint (k : ℕ) : IntegrableOn (fun t => t ^ k * g t) (Ioi 0) :=
    integrableOn_pow_mul_Ioi hg_oi hgi k
  have hg0_nn : 0 ≤ g 0 := by simpa using hg.nonneg 0
  have hm0_nn : 0 ≤ moment g 0 :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => by simpa [ht.le] using hg.nonneg t
  rcases hg0_nn.eq_or_lt with hg0 | hg0_pos
  · rw [← hg0, zero_mul]
    positivity
  rcases hm0_nn.eq_or_lt with hm0 | hm0_pos
  · have hae : g =ᵐ[volume.restrict (Ioi 0)] 0 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        simpa [(mem_Ioi.1 ht).le] using hg.nonneg t) hgi).1 (by simpa [moment] using hm0.symm)
    have hm1 : moment g 1 = 0 := integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
    rw [hm1, mul_zero, ← hm0, sq, zero_mul]
  let γ : ℝ := g 0 / moment g 0
  have hγ : 0 < γ := div_pos hg0_pos hm0_pos
  let h : ℝ → ℝ := fun t => g 0 * exp (-γ * t)
  have hh0 : moment h 0 = moment g 0 := by
    rw [moment_const_mul_exp hγ 0, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one]
    dsimp only [γ]
    field_simp
  have hh1 : moment h 1 = moment g 0 ^ 2 / g 0 := by
    rw [moment_const_mul_exp hγ 1, Nat.factorial_one, Nat.cast_one, mul_one,
      show (1 : ℕ) + 1 = 2 by rfl]
    dsimp only [γ]
    field_simp
  suffices hle : moment g 1 ≤ moment h 1 by
    rw [hh1] at hle
    exact (le_div_iff₀' hg0_pos).1 hle
  let A : Set ℝ := Ici (0 : ℝ) ∩ {t | h t ≤ g t}
  have hAconv : Convex ℝ A := ratio_superlevel_convex (convex_Ici 0) hg hg0_pos
  have h0_mem : (0 : ℝ) ∈ A := ⟨mem_Ici.2 le_rfl, by simp [h]⟩
  obtain ⟨hd0, heq0⟩ := integral_Ioi_pow_mul_diff_exp 0 hγ (by simpa using hint 0) (β := g 0)
  obtain ⟨hd1, heq1⟩ := integral_Ioi_pow_mul_diff_exp 1 hγ (by simpa using hint 1) (β := g 0)
  by_cases hAbdd : BddAbove A
  · let a := sSup A
    have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), (t - a) * (h t - g t) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      rcases lt_trichotomy t a with hta | rfl | hta
      · obtain ⟨y, hy, hty⟩ := (lt_csSup_iff hAbdd ⟨0, h0_mem⟩).1 hta
        have hmem := hAconv.ordConnected.out h0_mem hy ⟨ht.le, hty.le⟩
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.2 hmem.2)
      · simp
      · have hlt : g t < h t := by
          by_contra hge
          exact hta.not_ge (le_csSup hAbdd ⟨ht.le, not_lt.1 hge⟩)
        exact mul_nonneg (by linarith) (sub_pos.2 hlt).le
    have hid (t : ℝ) : (t - a) * (h t - g t) =
        t ^ 1 * (g 0 * exp (-γ * t) - g t) + (-a) * (t ^ 0 * (g 0 * exp (-γ * t) - g t)) := by
      dsimp only [h]
      simp only [pow_zero, pow_one, one_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ => hid t,
      integral_add hd1 (hd0.const_mul _), integral_const_mul, heq1, heq0, hh0, sub_self,
      mul_zero, add_zero] at h0
    linarith
  · have h_ae : g =ᵐ[volume.restrict (Ioi 0)] h := by
      have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t - h t := fun t ht => by
        obtain ⟨y, hy, hty⟩ : ∃ y ∈ A, t < y := by
          by_contra hno
          push Not at hno
          exact hAbdd ⟨t, fun y hy => hno y hy⟩
        exact sub_nonneg.2 (hAconv.ordConnected.out h0_mem hy ⟨ht.le, hty.le⟩).2
      have hd0' : IntegrableOn (fun t => g t - h t) (Ioi 0) :=
        hd0.neg.congr_fun (fun t _ => by simp [h]) measurableSet_Ioi
      have hint_zero : ∫ t in Ioi (0 : ℝ), (g t - h t) = 0 := by
        have h0' : (fun t => g t - h t) = fun t => -(t ^ 0 * (h t - g t)) := by
          ext t
          simp [h]
        rw [h0', integral_neg, heq0, hh0]
        ring
      have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi hpos) hd0').1 hint_zero
      filter_upwards [hae] with t ht
      dsimp only [Pi.zero_apply] at ht
      linarith
    have hm1 : moment g 1 = moment h 1 :=
      integral_congr_ae (h_ae.mono fun t ht => by dsimp only; rw [ht])
    exact hm1.le

end Moments

section Isotropic1D

private theorem integrable_pow_mul_of_isLogconcave {g : ℝ → ℝ} (hg : IsLogconcave g)
    (hgi : Integrable g) (k : ℕ) : Integrable (fun x => x ^ k * g x) := by
  obtain ⟨C, c, _, hc, hdec⟩ := hg.exists_exp_decay hgi
  have hexp : Integrable (fun x : ℝ => C * (|x| ^ k * exp (-c * |x|))) := by
    refine Integrable.const_mul ?_ C
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · have hio : IntegrableOn (fun x => (-x) ^ k * exp (-c * (-x))) (Iio (0 : ℝ)) := by
        have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by
          ext x
          simp
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ => t ^ k * exp (-c * t))
          (s := Ioi 0)
        exact hpre ▸ hmp.2 (integrableOn_pow_mul_exp hc k)
      refine (hio.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun x hx => ?_) measurableSet_Iic
      have hx_le : x ≤ 0 := mem_Iic.1 hx
      simp [abs_of_nonpos hx_le]
    · exact (integrableOn_pow_mul_exp hc k).congr_fun
        (fun x hx => by simp [abs_of_pos hx]) measurableSet_Ioi
  refine hexp.mono' ((continuous_pow k).aestronglyMeasurable.mul hgi.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (hg.nonneg x)]
  exact (mul_le_mul_of_nonneg_left (hdec x) (pow_nonneg (abs_nonneg x) k)).trans_eq (by ring)

private theorem shift_moments {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (z : ℝ) :
    let gp : ℝ → ℝ := fun t => g (z + t)
    let gm : ℝ → ℝ := fun t => g (z - t)
    IsLogconcave gp ∧ IntegrableOn gp (Ioi 0) ∧
      IsLogconcave gm ∧ IntegrableOn gm (Ioi 0) ∧
      moment gp 0 + moment gm 0 = 1 ∧
      moment gm 1 - moment gp 1 = z ∧
      moment gp 2 + moment gm 2 = (∫ x, x ^ 2 * g x) + z ^ 2 := by
  intro gp gm
  have hgp_lc : IsLogconcave gp :=
    hg.comp_affineMap (AffineMap.const ℝ ℝ z + AffineMap.id ℝ ℝ)
  have hgm_lc : IsLogconcave gm :=
    hg.comp_affineMap (AffineMap.const ℝ ℝ z - AffineMap.id ℝ ℝ)
  have hgp_int : Integrable gp := by
    simpa [gp, add_comm] using hgi.comp_add_right z
  have hgm_int : Integrable gm := by
    simpa [gm, sub_eq_add_neg, neg_add_eq_sub] using hgi.comp_neg.comp_add_right (-z)
  have h1 : Integrable (fun x => x * g x) := by
    simpa using integrable_pow_mul_of_isLogconcave hg hgi 1
  have h2 := integrable_pow_mul_of_isLogconcave hg hgi 2
  have hMp (k : ℕ) : moment gp k = ∫ x in Ioi z, (x - z) ^ k * g x := by
    have hmp := (measurePreserving_add_left volume z).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft z).measurableEmbedding (fun x => (x - z) ^ k * g x) (Ioi z)
    have hpre : (fun t => z + t) ⁻¹' Ioi z = Ioi (0 : ℝ) := by
      ext t
      simp
    simpa [moment, gp, hpre] using hmp
  have hMm (k : ℕ) : moment gm k = ∫ x in Iio z, (z - x) ^ k * g x := by
    have hmp := (Measure.measurePreserving_sub_left volume z).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft z).measurableEmbedding (fun x => (z - x) ^ k * g x) (Iio z)
    have hpre : (fun t => z - t) ⁻¹' Iio z = Ioi (0 : ℝ) := by
      ext t
      simp
    simpa [moment, gm, hpre] using hmp
  have hsplit (φ : ℝ → ℝ) (hφ : Integrable φ) :
      (∫ x in Iio z, φ x) + (∫ x in Ioi z, φ x) = ∫ x, φ x := by
    have hcom := integral_add_compl (s := Iio z) measurableSet_Iio hφ
    rwa [compl_Iio, integral_Ici_eq_integral_Ioi] at hcom
  have h0 : moment gp 0 + moment gm 0 = 1 := by
    have hs := hsplit g hgi
    rw [hMp 0, hMm 0]
    simp only [pow_zero, one_mul]
    rw [add_comm, hs, hg1]
  have hi1 : Integrable (fun x => (x - z) * g x) :=
    (h1.sub (hgi.const_mul z)).congr (.of_forall fun x => by simp [sub_mul])
  have hdiff1 : moment gm 1 - moment gp 1 = z := by
    have hs := hsplit (fun x => (x - z) * g x) hi1
    have hfull : ∫ x, (x - z) * g x = -z := by
      have hid : ∫ x, (x - z) * g x = ∫ x, x * g x - z * g x :=
        integral_congr_ae (.of_forall fun x => sub_mul x z (g x))
      rw [hid, integral_sub h1 (hgi.const_mul z), integral_const_mul, hmean, hg1]
      ring
    have hneg : ∫ x in Iio z, (x - z) * g x = -∫ x in Iio z, (z - x) * g x := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Iio fun x _ => by ring
    rw [hMp 1, hMm 1]
    simp only [pow_one]
    have hneg' : (∫ x in Iio z, (z - x) * g x) = -∫ x in Iio z, (x - z) * g x := by linarith
    rw [hneg']
    linarith [hs, hfull]
  have hi2 : Integrable (fun x => (x - z) ^ 2 * g x) :=
    ((h2.sub (h1.const_mul (2 * z))).add (hgi.const_mul (z ^ 2))).congr
      (.of_forall fun x => by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hsum2 : moment gp 2 + moment gm 2 = (∫ x, x ^ 2 * g x) + z ^ 2 := by
    have hs := hsplit (fun x => (x - z) ^ 2 * g x) hi2
    have hfull : ∫ x, (x - z) ^ 2 * g x = (∫ x, x ^ 2 * g x) + z ^ 2 := by
      have hid : ∀ x : ℝ, (x - z) ^ 2 * g x =
          (x ^ 2 * g x - 2 * z * (x * g x)) + z ^ 2 * g x := fun x => by ring
      have h12 : Integrable (fun x => x ^ 2 * g x - 2 * z * (x * g x)) :=
        h2.sub (h1.const_mul (2 * z))
      rw [integral_congr_ae (.of_forall hid),
        integral_add h12 (hgi.const_mul _),
        integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const_mul, hmean, hg1]
      ring
    have heq_m : ∫ x in Iio z, (z - x) ^ 2 * g x = ∫ x in Iio z, (x - z) ^ 2 * g x :=
      setIntegral_congr_fun measurableSet_Iio fun x _ => by ring
    rw [hMp 2, hMm 2, heq_m, add_comm, hs, hfull]
  exact ⟨hgp_lc, hgp_int.integrableOn, hgm_lc, hgm_int.integrableOn, h0, hdiff1, hsum2⟩

private theorem moment_two_lt_two_mul {g : ℝ → ℝ} (hg : IsLogconcave ((Ici (0 : ℝ)).indicator g))
    (hgi : IntegrableOn g (Ioi 0)) (hg1 : 1 < g 0) (hm0_pos : 0 < moment g 0) :
    moment g 2 < 2 * moment g 0 * moment g 1 := by
  have hg_oi : IsLogconcave ((Ioi (0 : ℝ)).indicator g) := isLogconcave_Ioi_of_Ici hg
  have hc := moment_factorial_logconcave 0 hg_oi hgi
  have hd := zero_mul_moment_one_le hg hgi
  simp only [Nat.cast_zero, zero_add] at hc
  have hm1_pos : 0 < moment g 1 := by
    by_contra hm1_le
    push Not at hm1_le
    have hm1_nn : 0 ≤ moment g 1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (pow_nonneg ht.le 1) (by simpa [ht.le] using hg.nonneg t)
    have hm1_0 : moment g 1 = 0 := le_antisymm hm1_le hm1_nn
    have hint1 : IntegrableOn (fun t => t * g t) (Ioi 0) := by
      simpa using integrableOn_pow_mul_Ioi hg_oi hgi 1
    have hae : g =ᵐ[volume.restrict (Ioi 0)] 0 := by
      have hae' := (setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          mul_nonneg (mem_Ioi.1 ht).le (by simpa [(mem_Ioi.1 ht).le] using hg.nonneg t))
        hint1).1 (by simpa [moment] using hm1_0)
      filter_upwards [hae', ae_restrict_mem measurableSet_Ioi] with t ht ht0
      exact (mul_eq_zero.1 ht).resolve_left ht0.ne'
    have hm0_0 : moment g 0 = 0 := integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
    linarith
  have h1 : moment g 1 < moment g 0 ^ 2 := by nlinarith
  have h2 : moment g 0 * moment g 2 < 2 * moment g 1 * moment g 0 ^ 2 := by nlinarith
  nlinarith

/-- Every mean-zero 1D log-concave density `g` with `1 ≤ ∫ x, x ^ 2 * g x` satisfies `g x ≤ 1`
for all `x : ℝ` (strengthening [LovaszVempala2007], Lemma 5.5(a), p. 17). -/
theorem le_one_of_isotropic {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (hvar : 1 ≤ ∫ x, x ^ 2 * g x) (z : ℝ) :
    g z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hgp_lc, hgp_int, hgm_lc, hgm_int, h0, hdiff1, hsum2⟩ :=
    shift_moments hg hgi hg1 hmean z
  let M0 := moment (fun t => g (z + t)) 0
  let M1 := moment (fun t => g (z + t)) 1
  let M2 := moment (fun t => g (z + t)) 2
  let N0 := moment (fun t => g (z - t)) 0
  let N1 := moment (fun t => g (z - t)) 1
  let N2 := moment (fun t => g (z - t)) 2
  have hMp_ci : IsLogconcave ((Ici (0 : ℝ)).indicator fun t => g (z + t)) :=
    hgp_lc.indicator (convex_Ici 0)
  have hMm_ci : IsLogconcave ((Ici (0 : ℝ)).indicator fun t => g (z - t)) :=
    hgm_lc.indicator (convex_Ici 0)
  have hM0_nn : 0 ≤ M0 := setIntegral_nonneg measurableSet_Ioi fun t _ => by
    simpa using hgp_lc.nonneg t
  have hN0_nn : 0 ≤ N0 := setIntegral_nonneg measurableSet_Ioi fun t _ => by
    simpa using hgm_lc.nonneg t
  have hM1_nn : 0 ≤ M1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (pow_nonneg ht.le 1) (hgp_lc.nonneg t)
  have hN1_nn : 0 ≤ N1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (pow_nonneg ht.le 1) (hgm_lc.nonneg t)
  have hM1_le : M1 ≤ M0 := by
    have hd := zero_mul_moment_one_le hMp_ci hgp_int
    rw [add_zero] at hd
    change g z * M1 ≤ M0 ^ 2 at hd
    have hM0_le : M0 ≤ 1 := by linarith [h0]
    nlinarith
  have hN1_le : N1 ≤ N0 := by
    have hd := zero_mul_moment_one_le hMm_ci hgm_int
    rw [sub_zero] at hd
    change g z * N1 ≤ N0 ^ 2 at hd
    have hN0_le : N0 ≤ 1 := by linarith [h0]
    nlinarith
  have hlow : 2 * (M0 * M1 + N0 * N1) ≤ M2 + N2 := by
    have hsum2' : M2 + N2 = (∫ x, x ^ 2 * g x) + z ^ 2 := hsum2
    have h1 : 1 + z ^ 2 ≤ M2 + N2 := by linarith [hvar, hsum2']
    have h2 : (M0 + N0) ^ 2 + (M1 - N1) ^ 2 =
        (M0 - M1) ^ 2 + (N0 - N1) ^ 2 + 2 * (M0 * N0 - M1 * N1) + 2 * (M0 * M1 + N0 * N1) := by
      ring
    have h3 : 0 ≤ (M0 - M1) ^ 2 + (N0 - N1) ^ 2 + 2 * (M0 * N0 - M1 * N1) := by
      have hprod : M1 * N1 ≤ M0 * N0 := mul_le_mul hM1_le hN1_le hN1_nn hM0_nn
      positivity
    have h0' : M0 + N0 = 1 := h0
    have hdiff' : M1 - N1 = -z := by
      dsimp only [M1, N1]
      linarith
    rw [h0', hdiff', neg_sq] at h2
    linarith
  have hup_m : (M0 = 0 → M2 = 0) ∧ (0 < M0 → M2 < 2 * M0 * M1) := by
    refine ⟨fun h0m => ?_, fun hpm => moment_two_lt_two_mul hMp_ci hgp_int (by simpa using hlt) hpm⟩
    have hae : (fun t => g (z + t)) =ᵐ[volume.restrict (Ioi 0)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t _ => hgp_lc.nonneg t) hgp_int).1 (by simpa [M0, moment] using h0m)
    exact integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
  have hup_n : (N0 = 0 → N2 = 0) ∧ (0 < N0 → N2 < 2 * N0 * N1) := by
    refine ⟨fun h0n => ?_, fun hpn => moment_two_lt_two_mul hMm_ci hgm_int (by simpa using hlt) hpn⟩
    have hae : (fun t => g (z - t)) =ᵐ[volume.restrict (Ioi 0)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t _ => hgm_lc.nonneg t) hgm_int).1 (by simpa [N0, moment] using h0n)
    exact integral_eq_zero_of_ae (hae.mono fun t ht => by simp [ht])
  rcases hM0_nn.eq_or_lt with hM0 | hM0_pos
  · have hN0_pos : 0 < N0 := by linarith [h0]
    have hM1_0 : M1 = 0 := by linarith
    have hM2_0 : M2 = 0 := hup_m.1 hM0.symm
    have hN2_lt : N2 < 2 * N0 * N1 := hup_n.2 hN0_pos
    rw [← hM0, hM1_0, hM2_0] at hlow
    simp only [zero_mul, zero_add] at hlow
    linarith
  · rcases hN0_nn.eq_or_lt with hN0 | hN0_pos
    · have hN1_0 : N1 = 0 := by linarith
      have hN2_0 : N2 = 0 := hup_n.1 hN0.symm
      have hM2_lt : M2 < 2 * M0 * M1 := hup_m.2 hM0_pos
      rw [← hN0, hN1_0, hN2_0] at hlow
      simp only [zero_mul, add_zero] at hlow
      linarith
    · linarith [hup_m.2 hM0_pos, hup_n.2 hN0_pos]

private theorem exists_gt_zero_of_not_antitone {f : ℝ → ℝ} (hf : IsLogconcave f)
    (hnant : ¬ AntitoneOn f (Ici 0)) : ∃ x > (0 : ℝ), f 0 < f x := by
  simp only [AntitoneOn, mem_Ici, not_forall, not_le] at hnant
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12, hlt⟩ := hnant
  rcases hx₁.eq_or_lt with rfl | hx₁_pos
  · exact ⟨x₂, lt_of_le_of_ne hx12 (fun h => by rw [← h] at hlt; exact hlt.false), hlt⟩
  · refine ⟨x₂, hx₁_pos.trans_le hx12, ?_⟩
    by_contra hle
    push Not at hle
    let t : ℝ := x₁ / x₂
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx₁ (hx₁.trans hx12),
      (div_le_one (hx₁_pos.trans_le hx12)).2 hx12⟩
    have hpt : (1 - t) • (0 : ℝ) + t • x₂ = x₁ := by
      simp only [smul_eq_mul, mul_zero, zero_add, t]
      exact div_mul_cancel₀ _ (hx₁_pos.trans_le hx12).ne'
    have hmid := hf.rpow_mul_le 0 x₂ t ht
    rw [hpt] at hmid
    have hmin : f x₂ ≤ f 0 ^ (1 - t) * f x₂ ^ t := by
      have h1 : f x₂ ^ (1 - t) ≤ f 0 ^ (1 - t) :=
        rpow_le_rpow (hf.nonneg x₂) hle (sub_nonneg.2 ht.2)
      have hmul := mul_le_mul_of_nonneg_right h1 (rpow_nonneg (hf.nonneg x₂) t)
      rwa [← rpow_add_of_nonneg (hf.nonneg x₂) (sub_nonneg.2 ht.2) ht.1,
        sub_add_cancel, rpow_one] at hmul
    linarith

private theorem pos_at_zero_and_antitone_side {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) :
    0 < g 0 ∧ (AntitoneOn g (Ici 0) ∨ AntitoneOn (fun t => g (-t)) (Ici 0)) := by
  have hIic : exp (-1) ≤ ∫ x in Iic (0 : ℝ), g x := by
    simpa [hmean] using hg.exp_neg_one_le_setIntegral_Iic_mean hgi hg1
  have hIci : exp (-1) ≤ ∫ x in Ici (0 : ℝ), g x := by
    simpa [hmean] using hg.exp_neg_one_le_setIntegral_Ici_mean hgi hg1
  have hg0_pos : 0 < g 0 := by
    by_contra hle
    push Not at hle
    have hg0 : g 0 = 0 := le_antisymm hle (hg.nonneg 0)
    have hex_neg : ∃ a < (0 : ℝ), 0 < g a := by
      by_contra hno
      push Not at hno
      have h0 : ∫ x in Iic (0 : ℝ), g x = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        hx.eq_or_lt.elim (fun h => h ▸ hg0) fun h => le_antisymm (hno x h) (hg.nonneg x)
      linarith [exp_pos (-1 : ℝ)]
    have hex_pos : ∃ b > (0 : ℝ), 0 < g b := by
      by_contra hno
      push Not at hno
      have h0 : ∫ x in Ici (0 : ℝ), g x = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        hx.eq_or_lt.elim (fun h => h ▸ hg0) fun h => le_antisymm (hno x h) (hg.nonneg x)
      linarith [exp_pos (-1 : ℝ)]
    obtain ⟨a, ha, hga⟩ := hex_neg
    obtain ⟨b, hb, hgb⟩ := hex_pos
    let t : ℝ := -a / (b - a)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
    have hba : b - a ≠ 0 := by linarith
    have hpt : (1 - t) • a + t • b = 0 := by
      simp only [smul_eq_mul, t]
      field_simp
      ring
    have hmid := hg.rpow_mul_le a b t ht
    rw [hpt, hg0] at hmid
    linarith [mul_pos (rpow_pos_of_pos hga (1 - t)) (rpow_pos_of_pos hgb t)]
  refine ⟨hg0_pos, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hx, hgx⟩ := exists_gt_zero_of_not_antitone hg hnot.1
  have hg_neg : IsLogconcave (fun t => g (-t)) :=
    hg.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
  obtain ⟨y, hy, hgy⟩ := exists_gt_zero_of_not_antitone hg_neg hnot.2
  let t : ℝ := y / (x + y)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.le (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩
  have hxy_pos : x + y ≠ 0 := by linarith
  have hpt : (1 - t) • (-y) + t • x = 0 := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hmid := hg.rpow_mul_le (-y) x t ht
  rw [hpt] at hmid
  have hlt1 : g 0 ^ (1 - t) < g (-y) ^ (1 - t) :=
    rpow_lt_rpow hg0_pos.le (by simpa using hgy)
      (sub_pos.2 (by rw [div_lt_one (by linarith)]; linarith))
  have hlt2 : g 0 ^ t ≤ g x ^ t := rpow_le_rpow hg0_pos.le hgx.le ht.1
  have hpow : g 0 = g 0 ^ (1 - t) * g 0 ^ t := by
    rw [← rpow_add hg0_pos, sub_add_cancel, rpow_one]
  have hm := mul_lt_mul_of_pos_right hlt1 (rpow_pos_of_pos hg0_pos t)
  linarith [hm.trans_le (mul_le_mul_of_nonneg_left hlt2 (rpow_nonneg (hg.nonneg (-y)) _))]

private theorem one_div_eight_le_of_antitone {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (hvar : ∫ x, x ^ 2 * g x ≤ 1)
    (hant : AntitoneOn g (Ici 0)) : (1 / 8 : ℝ) ≤ g 0 := by
  have hint2 : Integrable (fun x => x ^ 2 * g x) := integrable_pow_mul_of_isLogconcave hg hgi 2
  have hs0 := moment_antitone_sq_le 0 (fun t _ => hg.nonneg t) hant
    (by simpa using (integrable_pow_mul_of_isLogconcave hg hgi 1).integrableOn)
  have hs1 := moment_antitone_sq_le 1 (fun t _ => hg.nonneg t) hant hint2.integrableOn
  dsimp only at hs0 hs1
  norm_num at hs0 hs1
  have hm0_low : exp (-1) ≤ moment g 0 := by
    have hici := hg.exp_neg_one_le_setIntegral_Ici_mean hgi hg1
    rw [hmean, integral_Ici_eq_integral_Ioi] at hici
    simpa [moment] using hici
  have hm0_pos : 0 < moment g 0 := lt_of_lt_of_le (exp_pos _) hm0_low
  have hm2_up : moment g 2 ≤ 1 := by
    have hle : moment g 2 ≤ ∫ x, x ^ 2 * g x :=
      setIntegral_le_integral hint2 (.of_forall fun x => mul_nonneg (sq_nonneg x) (hg.nonneg x))
    exact hle.trans hvar
  have h3 : moment g 0 ^ 4 ≤ g 0 ^ 2 * (moment g 0 * (3 * moment g 2)) := by
    calc moment g 0 ^ 4 = (moment g 0 ^ 2) ^ 2 := by ring
      _ ≤ (g 0 * (2 * moment g 1)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hs0 2
      _ = g 0 ^ 2 * (2 * moment g 1) ^ 2 := by ring
      _ ≤ g 0 ^ 2 * (moment g 0 * (3 * moment g 2)) := mul_le_mul_of_nonneg_left hs1 (sq_nonneg _)
  have h4 : moment g 0 ^ 3 ≤ g 0 ^ 2 * (3 * moment g 2) := by nlinarith
  have hexp3 : exp (-3) ≤ g 0 ^ 2 * 3 := by
    have hpow : exp (-3) ≤ moment g 0 ^ 3 := by
      have := pow_le_pow_left₀ (exp_pos _).le hm0_low 3
      rwa [← exp_natCast_mul, show ((3 : ℕ) : ℝ) * (-1 : ℝ) = -3 by norm_num] at this
    have h3m : g 0 ^ 2 * (3 * moment g 2) ≤ g 0 ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  have hexp_bound : (1 / 8 : ℝ) ^ 2 * 3 < exp (-3) := by
    have h1' : exp 1 < 2.72 := lt_trans exp_one_lt_d9 (by norm_num)
    have h3e : exp 3 < 64 / 3 := by
      have he3 : exp 3 = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
      have hpow : exp 1 ^ 3 < 2.72 ^ 3 := pow_lt_pow_left₀ h1' (exp_pos 1).le (by norm_num)
      rw [he3]
      linarith [show (2.72 : ℝ) ^ 3 < 64 / 3 by norm_num]
    rw [exp_neg]
    have hinv : 3 / 64 < (exp 3)⁻¹ := (lt_inv_comm₀ (by positivity) (exp_pos 3)).2 (by linarith)
    linarith
  have hsq : (1 / 8 : ℝ) ^ 2 ≤ g 0 ^ 2 := by linarith
  nlinarith [hg.nonneg 0]

/-- Every mean-zero 1D log-concave density `g` with `∫ x, x ^ 2 * g x ≤ 1` satisfies `1 / 8 ≤ g 0`
(strengthening [LovaszVempala2007], Lemma 5.5(b), p. 17). -/
theorem one_div_eight_le_of_isotropic {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    (hg1 : ∫ x, g x = 1) (hmean : ∫ x, x * g x = 0) (hvar : ∫ x, x ^ 2 * g x ≤ 1) :
    (1 / 8 : ℝ) ≤ g 0 := by
  obtain ⟨_, hside⟩ := pos_at_zero_and_antitone_side hg hgi hg1 hmean
  rcases hside with hant | hant
  · exact one_div_eight_le_of_antitone hg hgi hg1 hmean hvar hant
  · let g' : ℝ → ℝ := fun t => g (-t)
    have hg'_lc : IsLogconcave g' :=
      hg.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
    have hg'_int : Integrable g' := hgi.comp_neg
    have hg'_1 : ∫ t, g' t = 1 := (integral_neg_eq_self g volume).trans hg1
    have hg'_mean : ∫ t, t * g' t = 0 := by
      have heq := integral_neg_eq_self (fun t => (-t) * g t) volume
      simp only [neg_mul, neg_neg, integral_neg] at heq
      have h0 : ∫ t, t * g (-t) = -∫ t, t * g t := by
        have := integral_neg_eq_self (fun t => t * g (-t)) volume
        simpa [neg_mul, integral_neg] using this.symm
      rw [h0, hmean, neg_zero]
    have hg'_var : ∫ t, t ^ 2 * g' t ≤ 1 := by
      have heq : ∫ t, t ^ 2 * g (-t) = ∫ t, t ^ 2 * g t := by
        have h := integral_neg_eq_self (fun t : ℝ => t ^ 2 * g (-t)) volume
        simp only [neg_sq, neg_neg] at h
        exact h.symm
      exact heq ▸ hvar
    simpa [g'] using one_div_eight_le_of_antitone hg'_lc hg'_int hg'_1 hg'_mean hg'_var hant

end Isotropic1D

section Witnesses

private example (n : ℕ) : moment (fun t => exp (-t)) n = (n.factorial : ℝ) := by
  have h1 : moment (fun t => exp (-t)) n = moment (fun t => (1 : ℝ) * exp (-1 * t)) n :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp
  rw [h1, moment_const_mul_exp one_pos n, one_pow, one_mul, div_one]

private example (n : ℕ) :
    let g := (Ici (0 : ℝ)).indicator (fun t => exp (-t))
    IsLogconcave ((Ici (0 : ℝ)).indicator g) ∧ IsLogconcave ((Ioi (0 : ℝ)).indicator g) ∧
      g 0 * moment g 1 = moment g 0 ^ 2 ∧
      (n + 1 : ℝ) * moment g n * moment g (n + 2) = (n + 2 : ℝ) * moment g (n + 1) ^ 2 := by
  intro g
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => -t) :=
    (-LinearMap.id (R := ℝ) (M := ℝ)).concaveOn (convex_Ici 0)
  have hg_ci : IsLogconcave g := by simpa [g] using isLogconcave_indicator_exp hconc
  have hg_ii : IsLogconcave ((Ici (0 : ℝ)).indicator g) := by
    rwa [Set.indicator_indicator, Set.inter_self]
  have hg_oi : IsLogconcave ((Ioi (0 : ℝ)).indicator g) := hg_ci.indicator (convex_Ioi 0)
  have hm (k : ℕ) : moment g k = (k.factorial : ℝ) := by
    have h1 : moment g k = moment (fun t => (1 : ℝ) * exp (-1 * t)) k :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        simp [g, (mem_Ioi.1 ht).le]
    rw [h1, moment_const_mul_exp one_pos k, one_pow, one_mul, div_one]
  refine ⟨hg_ii, hg_oi, ?_, ?_⟩
  · simp only [g, indicator_of_mem (mem_Ici.2 le_rfl), neg_zero, exp_zero, hm 0, hm 1,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, one_pow]
  · rw [hm n, hm (n + 1), hm (n + 2), Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

private example :
    let a := √3
    let g := (Icc (-a) a).indicator (fun _ => (2 * a)⁻¹)
    IsLogconcave g ∧ Integrable g ∧ ∫ x, g x = 1 ∧ ∫ x, x * g x = 0 ∧
      ∫ x, x ^ 2 * g x = 1 ∧ (∀ x, g x ≤ 1) ∧ (1 / 8 : ℝ) ≤ g 0 := by
  intro a g
  have ha : 0 < a := sqrt_pos.2 (by norm_num)
  have ha2 : a ^ 2 = 3 := sq_sqrt (by norm_num)
  have hg_lc : IsLogconcave g := by
    have hc : ConcaveOn ℝ (Icc (-a) a) (fun _ => Real.log (2 * a)⁻¹) :=
      concaveOn_const _ (convex_Icc (-a) a)
    simpa only [g, exp_log (by positivity : 0 < (2 * a)⁻¹)] using isLogconcave_indicator_exp hc
  have hgi : Integrable g :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hg1 : ∫ x, g x = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    field_simp
    ring
  have hmean : ∫ x, x * g x = 0 := by
    have heq : (fun x => x * g x) = (Icc (-a) a).indicator (fun x => x * (2 * a)⁻¹) := by
      ext x
      by_cases hx : x ∈ Icc (-a) a <;> simp [g, hx]
    rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ x ∈ uIcc (-a) a,
        HasDerivAt (fun t => t ^ 2 / 2 * (2 * a)⁻¹) (x * (2 * a)⁻¹) x := fun x _ =>
      (((hasDerivAt_pow 2 x).div_const 2).mul_const _).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)]
    ring
  have hvar : ∫ x, x ^ 2 * g x = 1 := by
    have heq : (fun x => x ^ 2 * g x) = (Icc (-a) a).indicator (fun x => x ^ 2 * (2 * a)⁻¹) := by
      ext x
      by_cases hx : x ∈ Icc (-a) a <;> simp [g, hx]
    rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hd : ∀ x ∈ uIcc (-a) a,
        HasDerivAt (fun t => t ^ 3 / 3 * (2 * a)⁻¹) (x ^ 2 * (2 * a)⁻¹) x := fun x _ =>
      (((hasDerivAt_pow 3 x).div_const 3).mul_const _).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_pow 2).mul continuous_const).intervalIntegrable _ _)]
    have h3 : a ^ 3 = 3 * a := by rw [pow_succ, ha2]
    rw [show (-a) ^ 3 = -(a ^ 3) by ring, h3]
    field_simp
    norm_num
  exact ⟨hg_lc, hgi, hg1, hmean, hvar,
    fun x => le_one_of_isotropic hg_lc hgi hg1 hmean hvar.ge x,
    one_div_eight_le_of_isotropic hg_lc hgi hg1 hmean hvar.le⟩

private example :
    let g := (Icc (1 : ℝ) (3 / 2)).indicator (fun _ => (2 : ℝ))
    IsLogconcave g ∧ Integrable g ∧ ∫ x, g x = 1 ∧ 1 ≤ ∫ x, x ^ 2 * g x ∧ 1 < g 1 := by
  intro g
  have hg_lc : IsLogconcave g := by
    have hc : ConcaveOn ℝ (Icc (1 : ℝ) (3 / 2)) (fun _ => Real.log 2) :=
      concaveOn_const _ (convex_Icc (1 : ℝ) (3 / 2))
    simpa only [g, exp_log (by norm_num : (0 : ℝ) < 2)] using isLogconcave_indicator_exp hc
  have hgi : Integrable g :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hg1 : ∫ x, g x = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hvar : 1 ≤ ∫ x, x ^ 2 * g x := by
    have heq : (fun x => x ^ 2 * g x) = (Icc (1 : ℝ) (3 / 2)).indicator (fun x => 2 * x ^ 2) := by
      ext x
      by_cases hx : x ∈ Icc (1 : ℝ) (3 / 2) <;> simp [g, hx, mul_comm]
    have h1 : (Icc (1 : ℝ) (3 / 2)).indicator (fun _ => (2 : ℝ)) ≤
        (Icc (1 : ℝ) (3 / 2)).indicator (fun x => 2 * x ^ 2) := fun x => by
      by_cases hx : x ∈ Icc (1 : ℝ) (3 / 2)
      · simp only [indicator_of_mem hx]
        nlinarith [hx.1]
      · simp [hx]
    rw [heq]
    have hmono := integral_mono hgi (((continuous_const.mul (continuous_pow 2)).continuousOn
      |>.integrableOn_Icc).integrable_indicator measurableSet_Icc) h1
    exact hg1.ge.trans hmono
  refine ⟨hg_lc, hgi, hg1, hvar, ?_⟩
  rw [show g 1 = 2 from indicator_of_mem (by norm_num : (1 : ℝ) ∈ Icc 1 (3 / 2)) _]
  norm_num

end Witnesses

end Cslib.ForMathlib.Convex
