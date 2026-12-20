/-
Copyright (c) 2021 Sébastien Gouëzel, Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite nets for unit spheres and operator norms

The unit ball in a finite-dimensional real normed space has a `1 / q`-net containing at most
`(2 * q + 1) ^ dim` points (`NormedSpace.exists_natInverseNet`), and for any `ε > 0` the unit
sphere has an internal `ε`-net of at most `(1 + 2 / ε) ^ dim` points
(`Cslib.ForMathlib.NormedSpace.exists_sphereNet`, [Vershynin2012], Lemma 5.2). On any sphere
`ε`-net, operator norms satisfy `‖T‖ ≤ C / (1 - ε)` (`ε < 1`, [Vershynin2012], Lemma 5.3) and, for
symmetric operators, quadratic-form discretization `‖T‖ ≤ C / (1 - 2 * ε)` (`ε < 1 / 2`,
[Vershynin2012], Lemma 5.4).

The net bounds specialize `Cslib.Metric.internalCoveringNumber_closedBall_toNat_le` and
`Cslib.Metric.packingNumber_closedBall_toNat_le`. The symmetric operator estimate uses Mathlib's
characterization of the norm of a symmetric operator by its Rayleigh quotients.

## Main results

* `NormedSpace.exists_natInverseNet`: a net of radius `1 / q` with `(2 * q + 1) ^ dim` centers.
* `Cslib.ForMathlib.NormedSpace.exists_sphereNet`: an internal `ε`-net of the unit sphere with
  at most `(1 + 2 / ε) ^ dim` points ([Vershynin2012], Lemma 5.2).
* `Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_sphere_net`,
  `Cslib.ForMathlib.ContinuousLinearMap.opNorm_sphere_net_bounds`: operator-norm discretization on
  a sphere `ε`-net ([Vershynin2012], Lemma 5.3).
* `Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_quadratic_sphere_net`,
  `ContinuousLinearMap.opNorm_le_of_quadratic_net`: quadratic-form net bounds for symmetric
  operators ([Vershynin2012], Lemma 5.4).

## References

* [R. Vershynin, *Introduction to the non-asymptotic analysis of random matrices*][Vershynin2012],
  Section 5.2.2, Lemmas 5.2–5.4 (`arXiv:1011.3027v7`, pp. 8–9).
-/

public section

section

open Metric

namespace Cslib.ForMathlib.NormedSpace

/-- **Sphere `ε`-net cardinality bound** ([Vershynin2012], Lemma 5.2, p. 8): in any
finite-dimensional real normed space `E` of dimension `d`, for every `ε > 0`, the unit sphere
`{x : E | ‖x‖ = 1}` admits an internal `ε`-net `s : Finset E` with `∀ y ∈ s, ‖y‖ = 1` and
`(s.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E`. -/
theorem exists_sphereNet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E ∧
      (∀ y ∈ s, ‖y‖ = 1) ∧ ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε := by
  have hlt : Cslib.Metric.internalCoveringNumber (sphere (0 : E) 1) ε < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hε.le).trans_lt
      ((Cslib.Metric.packingNumber_mono sphere_subset_closedBall ε).trans_lt
        (Cslib.Metric.packingNumber_closedBall_lt_top (0 : E) zero_le_one hε))
  obtain ⟨s, hcard, hs, hcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  refine ⟨s, ?_, fun y hy => by simpa only [mem_sphere, dist_zero_right] using hs y hy,
    fun x hx => ?_⟩
  · have hle : (s.card : ℝ) ≤
        ((Cslib.Metric.packingNumber (closedBall (0 : E) 1) ε).toNat : ℝ) := by
      exact_mod_cast (ENat.toNat_le_toNat
        (hcard.symm ▸ (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hε.le).trans
          (Cslib.Metric.packingNumber_mono sphere_subset_closedBall ε))
        (Cslib.Metric.packingNumber_closedBall_lt_top (0 : E) zero_le_one hε).ne)
    simpa only [mul_one] using hle.trans
      (Cslib.Metric.packingNumber_closedBall_toNat_le (0 : E) zero_le_one hε)
  · obtain ⟨y, hy, hxy⟩ := hcov x (by simpa only [mem_sphere, dist_zero_right] using hx)
    exact ⟨y, hy, by simpa only [dist_eq_norm] using hxy⟩

end Cslib.ForMathlib.NormedSpace

end

namespace NormedSpace

open Metric

/-- The unit ball has a net of radius `1 / q` with at most `(2 * q + 1) ^ dim` centers,
all of which belong to the unit ball. -/
theorem exists_natInverseNet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) (hq : 0 < q) :
    ∃ s : Finset E, s.card ≤ (2 * q + 1) ^ Module.finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ ≤ 1) ∧ ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ ≤ (1 : ℝ) / q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hε : (0 : ℝ) < 1 / q := one_div_pos.mpr hq'
  have hlt : Cslib.Metric.internalCoveringNumber (closedBall (0 : E) 1) (1 / q) < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hε.le).trans_lt
      (Cslib.Metric.packingNumber_closedBall_lt_top (0 : E) zero_le_one hε)
  obtain ⟨s, hcard, hs, hcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  refine ⟨s, ?_, fun x hx => by simpa only [mem_closedBall, dist_zero_right] using hs x hx,
    fun x hx => ?_⟩
  · have hbound := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le (0 : E) zero_le_one hε
    rw [← hcard, ENat.toNat_natCast] at hbound
    have hbase : 1 + 2 * (1 : ℝ) / (1 / (q : ℝ)) = ((2 * q + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hbase] at hbound
    exact_mod_cast hbound
  · obtain ⟨y, hy, hxy⟩ := hcov x (by simpa only [mem_closedBall, dist_zero_right] using hx)
    exact ⟨y, hy, by simpa only [dist_eq_norm] using hxy⟩

end NormedSpace

section

open ContinuousLinearMap

namespace Cslib.ForMathlib.ContinuousLinearMap

private lemma sphereNet_eps_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (s : Finset E) {ε : ℝ}
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε) : 0 ≤ ε := by
  obtain ⟨u₀, hu₀⟩ :=
    (NormedSpace.sphere_nonempty.2 zero_le_one : (Metric.sphere (0 : E) 1).Nonempty)
  rw [Metric.mem_sphere, dist_zero_right] at hu₀
  obtain ⟨y₀, _, hy₀⟩ := hnet u₀ hu₀
  exact (norm_nonneg _).trans hy₀

private lemma opNorm_zero_of_subsingleton {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton E] (T : E →L[ℝ] F) : ‖T‖ = 0 := by
  have hT0 : T = 0 := ContinuousLinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  rw [hT0, norm_zero]

/-- **Operator-norm discretization on a sphere `ε`-net** ([Vershynin2012], Lemma 5.3, p. 8): if
`s` is an `ε`-net of the unit sphere `{x : E | ‖x‖ = 1}` with `ε < 1` and `‖T y‖ ≤ C` for all
`y ∈ s` (`0 ≤ C`), then `‖T‖ ≤ C / (1 - ε)`. -/
theorem opNorm_le_of_sphere_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (s : Finset E)
    {ε C : ℝ} (hε' : ε < 1) (hC : 0 ≤ C)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, ‖T y‖ ≤ C) : ‖T‖ ≤ C / (1 - ε) := by
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε'
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [opNorm_zero_of_subsingleton T]
    exact div_nonneg hC h1mε.le
  have hε0 : 0 ≤ ε := sphereNet_eps_nonneg s hnet
  have hstep : ‖T‖ ≤ C + ε * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
    obtain ⟨y, hy, huy⟩ := hnet u hu
    have hTu : ‖T u‖ ≤ C + ε * ‖T‖ := by
      calc ‖T u‖ = ‖T y + T (u - y)‖ := by rw [← map_add, add_sub_cancel]
        _ ≤ ‖T y‖ + ‖T (u - y)‖ := norm_add_le _ _
        _ ≤ C + ‖T‖ * ‖u - y‖ := add_le_add (hbound y hy) (T.le_opNorm _)
        _ ≤ C + ‖T‖ * ε := by gcongr
        _ = C + ε * ‖T‖ := by ring
    have hscale : ‖T x‖ = ‖x‖ * ‖T u‖ := by
      have hxnorm : x = ‖x‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      conv_lhs => rw [hxnorm, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hTu (norm_nonneg x)
  exact (le_div_iff₀ h1mε).2 (by nlinarith)

/-- **Two-sided operator-norm discretization on a sphere `ε`-net** ([Vershynin2012], Lemma 5.3,
p. 8): for any `ε`-net `s` of the unit sphere (`∀ y ∈ s, ‖y‖ ≤ 1`, `ε < 1`),
`sSup ((fun y => ‖T y‖) '' (s : Set E)) ≤ ‖T‖ ≤ (1 - ε)⁻¹ * sSup ((fun y => ‖T y‖) '' (s : Set E))`.
-/
theorem opNorm_sphere_net_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (s : Finset E)
    {ε : ℝ} (hε' : ε < 1)
    (hs : ∀ y ∈ s, ‖y‖ ≤ 1)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε) :
    sSup ((fun y => ‖T y‖) '' (s : Set E)) ≤ ‖T‖ ∧
      ‖T‖ ≤ (1 - ε)⁻¹ * sSup ((fun y => ‖T y‖) '' (s : Set E)) := by
  let S : Set ℝ := (fun y => ‖T y‖) '' (s : Set E)
  have hS_bdd : BddAbove S := (s.finite_toSet.image _).bddAbove
  have hM_nn : 0 ≤ sSup S := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp [S]
    · exact (norm_nonneg (T y)).trans (le_csSup hS_bdd ⟨y, hy, rfl⟩)
  refine ⟨?_, ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp [norm_nonneg]
    · refine csSup_le ⟨‖T y‖, y, hy, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact T.unit_le_opNorm z (hs z hz)
  · rw [inv_mul_eq_div]
    exact opNorm_le_of_sphere_net T s hε' hM_nn hnet fun z hz =>
      le_csSup hS_bdd ⟨z, hz, rfl⟩

/-- **Quadratic-form discretization on a sphere `ε`-net** ([Vershynin2012], Lemma 5.4, pp. 8–9):
for a symmetric operator `T` and an `ε`-net `s` of the unit sphere (`ε < 1 / 2`,
`∀ y ∈ s, ‖y‖ ≤ 1`), bounding `|inner ℝ (T y) y| ≤ C` on `s` yields `‖T‖ ≤ C / (1 - 2 * ε)`.
(Note: [Vershynin2012], Lemma 5.4 prints `ε ∈ [0, 1)`, which is tightened here to `ε < 1 / 2` so
`1 - 2 * ε > 0`.) -/
theorem opNorm_le_of_quadratic_sphere_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : T.IsSymmetric) (s : Finset E)
    {ε C : ℝ} (hε' : ε < 1 / 2) (hC : 0 ≤ C)
    (hs : ∀ y ∈ s, ‖y‖ ≤ 1)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, |inner ℝ (T y) y| ≤ C) : ‖T‖ ≤ C / (1 - 2 * ε) := by
  have h1m2ε : 0 < 1 - 2 * ε := by linarith
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [opNorm_zero_of_subsingleton T]
    exact div_nonneg hC h1m2ε.le
  have hε0 : 0 ≤ ε := sphereNet_eps_nonneg s hnet
  have hstep : ‖T‖ ≤ C + 2 * ε * ‖T‖ := by
    conv_lhs => rw [T.norm_eq_iSup_rayleighQuotient hT]
    apply ciSup_le
    intro x
    by_cases hx : x = 0
    · simp only [hx, rayleighQuotient_apply_zero, abs_zero]
      positivity
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
    have hq : T.rayleighQuotient u = T.rayleighQuotient x :=
      T.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx))
    rw [← hq]
    simp only [rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real, hu, one_pow, div_one]
    obtain ⟨y, hy, huy⟩ := hnet u hu
    have hε0 : 0 ≤ ε := (norm_nonneg _).trans huy
    have hTu : ‖T (u - y)‖ ≤ ‖T‖ * ε :=
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left huy (norm_nonneg T))
    have hTy : ‖T y‖ ≤ ‖T‖ := by
      simpa only [mul_one] using
        (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs y hy) (norm_nonneg T))
    have hd : |inner ℝ (T u) u - inner ℝ (T y) y| ≤ 2 * ε * ‖T‖ := by
      calc
        |inner ℝ (T u) u - inner ℝ (T y) y| =
            |inner ℝ (T (u - y)) u + inner ℝ (T y) (u - y)| := by
          rw [map_sub, inner_sub_left, inner_sub_right]
          congr 1
          ring
        _ ≤ |inner ℝ (T (u - y)) u| + |inner ℝ (T y) (u - y)| := abs_add_le _ _
        _ ≤ ‖T (u - y)‖ * ‖u‖ + ‖T y‖ * ‖u - y‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖T‖ * ε * 1 + ‖T‖ * ε := by gcongr; exact hu.le
        _ = 2 * ε * ‖T‖ := by ring
    calc
      |inner ℝ (T u) u| =
          |inner ℝ (T y) y + (inner ℝ (T u) u - inner ℝ (T y) y)| := by congr 1; ring
      _ ≤ |inner ℝ (T y) y| + |inner ℝ (T u) u - inner ℝ (T y) y| := abs_add_le _ _
      _ ≤ C + 2 * ε * ‖T‖ := add_le_add (hbound y hy) hd
  apply (le_div_iff₀ (by linarith : 0 < 1 - 2 * ε)).2
  nlinarith

end Cslib.ForMathlib.ContinuousLinearMap

end

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form on an `ε`-net of the unit ball bounds the norm of a symmetric operator,
with approximation factor `1 / (1 - 2 * ε)`. -/
theorem opNorm_le_of_quadratic_net (T : E →L[ℝ] E) (hT : T.IsSymmetric) (s : Finset E)
    {ε C : ℝ} (_hε : 0 ≤ ε) (hε' : ε < 1 / 2) (hC : 0 ≤ C)
    (hs : ∀ y ∈ s, ‖y‖ ≤ 1)
    (hnet : ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, |inner ℝ (T y) y| ≤ C) : ‖T‖ ≤ C / (1 - 2 * ε) :=
  Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_quadratic_sphere_net
    T hT s hε' hC hs (fun x hx => hnet x hx.le) hbound

end ContinuousLinearMap
