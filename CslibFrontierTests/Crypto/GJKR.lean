/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR

/-!
# Checked instances for Joint-Feldman rushing bias and GJKR `New-DKG`

Concrete non-vacuity and boundary witnesses for
`CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR`:
- Balanced predicate bias on `ZMod 4`: `3/4` vs `1/2` (and `rushingBiasKeyDist ≠ uniform`).
- Odd-order near-balanced predicate bias on `ZMod 11`: `85/121` vs `5/11`.
- Trivial predicate boundary (`P = fun _ => true`): zero bias (`1 - 1 = 0`).
- `schnorrGroups` (`p = 23`, `q = 11`, `g = 2`, `h = 3 • g`, `Party = Fin 5`, `t = 2`) witness for
  `newDKG_publicKey_uniform_of_ne_zero`, `newDKG_realViewKeyDist_eq_simulated`, and
  `newDKG_viewDist_eq_simDist`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG
open Cslib.Crypto.Protocols.Threshold.DKG.GJKR
open scoped ENNReal

/-- Balanced predicate on `ZMod 4` (`P x = decide (x.val < 2)`): rushing bias reaches `3/4`
instead of `1/2`, so the distribution is non-uniform. -/
example :
    let P : ZMod 4 → Bool := fun x => decide (x.val < 2)
    ((rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P).toOuterMeasure {y | P y = true}).toReal =
        3 / 4 ∧
      ((PMF.uniformOfFintype (ZMod 4)).toOuterMeasure {y | P y = true}).toReal = 1 / 2 ∧
      rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P ≠ PMF.uniformOfFintype (ZMod 4) := by
  intro P
  have hg : Function.Bijective fun a : ZMod 4 => a • (1 : ZMod 4) := by
    simp [smul_eq_mul]
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 4 => P y = true).card =
      Fintype.card (ZMod 4) := by decide
  have hpos : 0 < (Finset.univ.filter fun y : ZMod 4 => P y = true).card := by decide
  have hlt : (Finset.univ.filter fun y : ZMod 4 => P y = true).card <
      Fintype.card (ZMod 4) := by decide
  have ⟨h1, h2⟩ := rushingBias_balanced (1 : ZMod 4) hg P hbal
  exact ⟨h1, h2, rushingBiasKeyDist_ne_uniform (1 : ZMod 4) hg P hpos hlt⟩

/-- Odd-order near-balanced predicate on `ZMod 11` (`P x = decide (x.val < 5)`): rushing bias
reaches `10 * 34 / (4 * 121) = 85 / 121` instead of `5 / 11`. -/
example :
    let P : ZMod 11 → Bool := fun x => decide (x.val < 5)
    ((rushingBiasKeyDist (ZMod 11) (1 : ZMod 11) P).toOuterMeasure {y | P y = true}).toReal =
        85 / 121 ∧
      ((PMF.uniformOfFintype (ZMod 11)).toOuterMeasure {y | P y = true}).toReal = 5 / 11 := by
  intro P
  have hg : Function.Bijective fun a : ZMod 11 => a • (1 : ZMod 11) := by
    simp [smul_eq_mul]
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 11 => P y = true).card + 1 =
      Fintype.card (ZMod 11) := by decide
  have ⟨h1, h2⟩ := rushingBias_balanced_odd (1 : ZMod 11) hg P hbal
  have hcard : (Fintype.card (ZMod 11) : ℝ) = 11 := by norm_num
  rw [hcard] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Boundary check: a constant predicate (`density = 1`) exhibits zero rushing bias. -/
example :
    ((rushingBiasKeyDist (ZMod 5) (1 : ZMod 5) (fun _ => true)).toOuterMeasure
        {_y | true = true}).toReal -
      ((PMF.uniformOfFintype (ZMod 5)).toOuterMeasure {_y | true = true}).toReal = 0 := by
  have hg : Function.Bijective fun a : ZMod 5 => a • (1 : ZMod 5) := by
    simp [smul_eq_mul]
  rw [rushingBias_sub_uniform (1 : ZMod 5) hg (fun _ => true)]
  have hd : density (fun _ : ZMod 5 => true) = 1 := by
    simp [density]
  rw [hd]
  norm_num

/-- Non-vacuity witness for `New-DKG` on `schnorrGroups` (`p = 23`, `q = 11`, `g = 2`, `h = 3 • g`,
`Party = Fin 5`, threshold `t = 2`, corrupt coalition `I = {0, 1}`, honest dealer `i₀ = 2`):
exercises `qual_authorized`, `newDKG_publicKey_uniform_of_ne_zero`,
`newDKG_realViewKeyDist_eq_simulated`, and `newDKG_viewDist_eq_simDist`. -/
example :
    ∃ (d : schnorrGroups.Desc),
      letI : Fintype (schnorrGroups.Carrier d) :=
        Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective d)
      ∃ (params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5))
        (h : schnorrGroups.Carrier d)
        (I : Finset (Fin 5))
        (i₀ : Fin 5)
        (adv : Adversary params (schnorrGroups.Carrier d) I),
        h ≠ 0 ∧
        KeepsHonest adv ∧
        publicKeyDist params (schnorrGroups.generator d) h I adv =
          PMF.uniformOfFintype (schnorrGroups.Carrier d) ∧
        realViewKeyDist params (schnorrGroups.generator d) h I adv =
          (PMF.uniformOfFintype (schnorrGroups.Carrier d)).bind fun y =>
            (simViewDist params (schnorrGroups.generator d) h I I i₀ adv y).map (·, y) := by
  let d : schnorrGroups.Desc := ⟨(23, 11, 2), {
    prime_modulus := by decide
    prime_order := by decide
    one_lt_generator := by decide
    generator_lt := by decide
    generator_pow := by decide
  }⟩
  let _ : Fintype (schnorrGroups.Carrier d) :=
    Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective d)
  let params11 : Shamir.Params (ZMod 11) (Fin 5) := {
    threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide
  }
  let params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5) := params11
  let h : schnorrGroups.Carrier d := (3 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d
  have h3 : (3 : ZMod (schnorrGroups.order d)) ≠ 0 := by
    change (3 : ZMod 11) ≠ 0; decide
  have hh : h ≠ 0 := fun h0 =>
    h3 (schnorrGroups.smul_generator_injective d (by simpa [h] using h0))
  let I : Finset (Fin 5) := {0, 1}
  have hI : I.card = params.threshold := by
    change ({0, 1} : Finset (Fin 5)).card = 2; decide
  have hi₀ : (2 : Fin 5) ∈ Finset.univ \ I := by decide
  let adv : Adversary params (schnorrGroups.Carrier d) I := fun _ =>
    PMF.pure { qual := Finset.univ, secret := 0, tail := 0 }
  have hadv : KeepsHonest adv := fun _ out hout => by
    simp only [adv, PMF.mem_support_pure_iff] at hout
    rw [hout]
    exact Finset.subset_univ _
  exact ⟨d, params, h, I, 2, adv, hh, hadv,
    newDKG_publicKey_uniform_of_ne_zero schnorrGroups d params hh hI.le adv hadv,
    newDKG_realViewKeyDist_eq_simulated params (schnorrGroups.generator d) h
      (schnorrGroups.smul_generator_bijective d) ⟨3, h3, rfl⟩ Finset.Subset.rfl hI hi₀ adv hadv⟩
