/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowInduction
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RewardInduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The estimates satisfy the invariant

All tasks are accurate at every budget, up to a constant times their allowance. The constants are
fixed before the matrix, the field and the budget.

## Main results

* `exists_trusted`: the invariant holds at every budget.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 7–8 (preprint, not peer reviewed). The ranks and the treatment of closed tasks follow the
  formalization that accompanies the preprint; the tables, the induction and the proofs do not.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation

variable {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {B : HierarchyBase HP} {e₀ : ZMod P → ℝ} {Hz : Horizon P} {p : EstimatorParams} {Cb : ℝ}

theorem not_open_zero (A r a u : ℕ) : ¬Open A 0 r a u := by
  unfold Open
  omega

/-- The vectors are in the unit interval. -/
theorem vecEst_mem (he : ∀ x, e₀ x ∈ Set.Icc 0 1) (E : ℕ → Estimates P HP) (M : ℕ)
    (v : VecTask P) (σ : Environment P 3) (x : ZMod P) : vecEst p e₀ E M v σ x ∈ Set.Icc 0 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  unfold vecEst
  split
  · split_ifs
    · exact h0
    · exact he x
  · split_ifs
    · exact vecEstimate_mem _ _ _ _ _ _ _ _
    · exact h0

/-- The estimates have the shape at every budget. -/
theorem shaped_estimates (hζ : 0 < p.ζ) (he : ∀ x, e₀ x ∈ Set.Icc 0 1) (M : ℕ) :
    (estimates p B e₀ M).Shaped := by
  rw [estimates_eq]
  exact ⟨fun τ => shape_rowEst p hζ B _ M τ, fun v σ x => vecEst_mem he _ M v σ x⟩

theorem shaped_zero : (⟨0, 0⟩ : Estimates P HP).Shaped :=
  ⟨fun τ => shape_zero τ, fun _ _ _ => ⟨le_rfl, zero_le_one⟩⟩

/-- The estimates at budget zero are zero. -/
theorem estimates_zero : (estimates p B e₀ 0).row = 0 ∧ (estimates p B e₀ 0).vec = 0 := by
  rw [estimates_eq]
  refine ⟨?_, ?_⟩
  · funext τ σ x y
    simp only [estStep, rowEst, not_open_zero, ↓reduceIte, Pi.zero_apply]
  · funext v σ x
    simp only [estStep, vecEst, Pi.zero_apply]
    split
    · exact ite_eq_left trivial
    · exact ite_eq_right (not_open_zero _ _ _ _)

variable (HP) in
/-- **The invariant holds at every budget.** -/
theorem exists_trusted : ∃ (pad ζBits ηBits : ℕ) (Cb : ℝ) (A₀ : ℕ),
    let ζ : ℝ := (2 ^ ζBits)⁻¹
    let η : ℝ := (2 ^ ηBits)⁻¹
    0 < ζ ∧ 1 ≤ Cb ∧
    2 * entryCap HP ≤ 16 ^ pad ∧
    ∀ (P : ℕ) [Fact P.Prime] (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (Hz : Horizon P)
      (p : EstimatorParams), p.pad = pad → p.ζ = ζ → p.η = η → A₀ ≤ p.A →
      walkContraction 3 ^ (2 * p.walk) ≤ ((2 * 256 : ℝ)⁻¹) ^ 4 → (∀ x, e₀ x ∈ Set.Icc 0 1) →
      (∀ l, B.Fits Hz l → ∀ z, rewardVec B e₀ l z ∈ Set.Icc 0 1) →
      ∀ M, Trusted p B e₀ Hz Cb M (estimates p B e₀ M) := by
  obtain ⟨pad, ζBits, ηBits, C, hζ, hd, hC, hrow⟩ := exists_row_step HP
  obtain ⟨Lκ, hLκ, hκ⟩ := exists_kappa_root HP
  have hcap := one_le_tableCap (HP := HP)
  have hK1 : (1 : ℝ) ≤ HP.K := by exact_mod_cast HierarchyBase.K_pos (HP := HP)
  set Cb : ℝ := HP.K * tableCap HP * 16
  have hKc : (1 : ℝ) ≤ HP.K * tableCap HP := one_le_mul_of_one_le_of_one_le hK1 hcap
  have hCb : 1 ≤ Cb := by dsimp only [Cb]; linarith
  have hCb16 : 16 ≤ Cb := by dsimp only [Cb]; linarith
  have hCb4 : Cb ≤ Cb ^ 4 := le_self_pow₀ hCb (by decide)
  set D : ℝ := C + 30 * subConst HP + 30 * (2 * (HP.m + 1) * rewardConst HP Lκ) + 1
  have hs0 := subConst_nonneg (HP := HP)
  have hrc := rewardConst_nonneg (HP := HP) hLκ
  have hR : 0 ≤ 30 * (2 * ((HP.m : ℝ) + 1) * rewardConst HP Lκ) := by positivity
  obtain ⟨A₀, hA₀⟩ := pow_unbounded_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  refine ⟨pad, ζBits, ηBits, Cb, A₀, hζ, hCb, hd, ?_⟩
  intro P _ B e₀ Hz p hpad hpζ hpη hA hwalk he hrew M
  have hDA : D ≤ (2 : ℝ) ^ p.A :=
    hA₀.le.trans (pow_le_pow_right₀ (by norm_num) hA)
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ p.A := one_le_pow₀ (by norm_num)
  have hA₁ : C ≤ ((2 : ℝ) ^ p.A) ^ 4 := by
    refine le_trans ?_ (le_self_pow₀ h2A (by decide))
    refine le_trans ?_ hDA
    dsimp only [D]
    linarith
  have hA₂ : 30 * subConst HP ≤ (2 : ℝ) ^ p.A := by
    refine le_trans ?_ hDA
    dsimp only [D]
    linarith
  have hA₃ : 30 * (2 * (HP.m + 1) * rewardConst HP Lκ) ≤ (2 : ℝ) ^ p.A := by
    refine le_trans ?_ hDA
    dsimp only [D]
    linarith
  have hCb0 : 0 ≤ Cb := by linarith
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · obtain ⟨h0, h0'⟩ := estimates_zero (p := p) (B := B) (e₀ := e₀)
      refine ⟨fun τ hτ => ?_, fun v hv => ?_⟩
      · rw [h0]
        refine (rootDistPow_zero_le (Hz := Hz) (hτ.geo.u_le.trans hτ.geo.roof_le)
          (shape_truth p (hpζ ▸ hζ) B τ)).trans (hCb4.trans (pow_le_pow_left₀ hCb0 ?_ 4))
        exact le_mul_of_one_le_right hCb0 (one_le_allowance (not_open_zero _ _ _ _))
      · rw [h0']
        refine (vertexNormPow_unit_le (Hz := Hz) v.frame (copyBase P HP) ?_ fun σ x => ?_).trans
          ((hCb16.trans hCb4).trans (pow_le_pow_left₀ hCb0 (le_mul_of_one_le_right hCb0
            (one_le_allowance (not_open_zero _ _ _ _))) 4))
        · have := hv.u_le
          exact le_trans (by change v.u ≤ _; omega) hv.roof_le
        · have hmem : v.truth B e₀ x ∈ Set.Icc 0 1 := by
            rcases hk : v.kind with i | _
            · rw [VecTask.truth, hk]
              exact detVec_mem v.stage i x
            · rw [VecTask.truth, hk]
              exact hrew v.stage hv.fits x
          simp only [Pi.zero_apply, sub_zero]
          rw [abs_of_nonneg hmem.1]
          exact hmem.2
    · set E : ℕ → Estimates P HP := fun m => if m < M then estimates p B e₀ m else ⟨0, 0⟩
      have hE (m : ℕ) (hm : m < M) : Trusted p B e₀ Hz Cb m (E m) := by
        have : E m = estimates p B e₀ m := ite_eq_left hm
        rw [this]
        exact ih m hm
      have hshape (m : ℕ) : (E m).Shaped := by
        by_cases hm : m < M
        · have : E m = estimates p B e₀ m := ite_eq_left hm
          rw [this]
          exact shaped_estimates (hpζ ▸ hζ) he m
        · have : E m = ⟨0, 0⟩ := ite_eq_right hm
          rw [this]
          exact shaped_zero
      have hE0 : E 0 = estimates p B e₀ 0 := ite_eq_left hM
      obtain ⟨h0, h0'⟩ := estimates_zero (p := p) (B := B) (e₀ := e₀)
      have hr0 : (E 0).row = 0 := by rw [hE0, h0]
      have hv0 : (E 0).vec = 0 := by rw [hE0, h0']
      rw [estimates_eq]
      refine ⟨fun τ hτ => ?_, fun v hv => ?_⟩
      · exact hrow P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hCb4 hA₁ hM hτ hE hshape hr0
      · rcases hk : v.kind with i | _
        · exact detector_step hwalk hCb (hCb16.trans hCb4) hA₂ hM hv hk hE hshape hr0
        · exact reward_step hLκ hκ hwalk hCb (hCb16.trans hCb4) hA₃ hM hv hk
            (fun l hl z => hrew l (hv.fits.mono hl) z) hE hshape hv0

end Matrix.HierarchyParams.H4RankEnvironment
