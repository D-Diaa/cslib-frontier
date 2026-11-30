/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineErrs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The induction step for tables

If the invariant holds at all smaller budgets, it holds for the tables at the budget.

## Main results

* `exists_taskTable_error`: the error of a row function on the compressed rows of a task.
* `exists_row_step`: the induction step, for the loss of precision per rank large enough.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression
  Matrix.FourthRootHierarchyParams.NormalizedRow NormalizedMoments
open scoped BigOperators

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- The true second signal of a task. -/
@[expose] noncomputable def secondTrue {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (B : HierarchyBase HP) (τ : RowTask P HP) :
    Matrix (ZMod P) (ZMod P) ℝ :=
  open Classical in
  conditionalTableMean (τ.frame.X (copyBase P HP)) (τ.frame.Y (copyBase P HP) τ.frame.t)
    (prepTrue B τ)

/-- The preparations are bounded by one, and vanish at light entries. -/
theorem prepTrue_mem {P : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (B : HierarchyBase HP) (τ : RowTask P HP) (σ : Environment P 3) (x y : ZMod P) :
    prepTrue B τ σ x y ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → prepTrue B τ σ x y = 0) := by
  have hprep : prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
      (τ.matrix B) σ x y ∈ Set.Icc 0 1 ∧ (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 →
        prepTruth τ.frame (copyBase P HP) HP.K (polynomialPrepCutoff4 HP.θ) HP.ρ
          (τ.matrix B) σ x y = 0) := by
    refine ⟨⟨mul_nonneg (polynomialPrepCutoff4_nonneg _ _) (HP.ρ_nonneg _),
      (mul_le_of_le_one_left (HP.ρ_nonneg _) (polynomialPrepCutoff4_le_one _ _)).trans
        (HP.ρ_le_one _)⟩,
      fun h => ?_⟩
    rw [prepTruth, polynomialPrepCutoff4_eq_zero HP.θ_pos h, zero_mul]
  have hnarrow : narrowPrep τ.frame (copyBase P HP) HP.K (colCap HP) (polynomialAuxCutoff4 HP.θ)
      HP.incomingCutoff (polynomialPrepCutoff4 HP.θ) HP.ρ (τ.matrix B) σ x y ∈ Set.Icc 0 1 ∧
      (τ.matrix B x y / rate τ.frame.a ≤ HP.θ / 2 → narrowPrep τ.frame (copyBase P HP) HP.K
        (colCap HP) (polynomialAuxCutoff4 HP.θ) HP.incomingCutoff (polynomialPrepCutoff4 HP.θ)
          HP.ρ (τ.matrix B) σ x y = 0) := by
    unfold narrowPrep
    refine ⟨⟨mul_nonneg hprep.1.1 (incoming_mem _).1,
      (mul_le_of_le_one_left (incoming_mem _).1 hprep.1.2).trans (incoming_mem _).2⟩, fun h => ?_⟩
    rw [hprep.2 h, zero_mul]
  obtain ⟨F, l, κ, b⟩ := τ
  cases κ <;> cases b <;> first
    | exact hprep
    | exact hnarrow
    | exact ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩

open Classical in
/-- **The error of a row function** on the compressed rows of a task. -/
theorem exists_taskTable_error {e g η₀ T R₀ L ζ scale η : ℝ} (hs : 0 < scale)
    (hmargin : scale ≤ η₀) (hsmall : |ζ| ≤ scale / 2) (hcapscale : scale ≤ T / 10000)
    (hη : 0 < η) (hηs : η ≤ scale) (hη1 : η ≤ 1) (hηθ : η ≤ 4096 * (HP.θ / 2)) (pad : ℕ)
    (hd : 2 * entryCap HP ≤ 16 ^ pad) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : ℝ → ℝ → ℝ → ℝ}, RowFunction H e g η₀ T R₀ L →
      ∀ (P : ℕ) [Fact P.Prime] (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (Hz : Horizon P)
        (p : EstimatorParams) (Cb : ℝ) (M : ℕ) (E : ℕ → Estimates P HP) (τ : RowTask P HP),
        p.pad = pad → p.ζ = ζ → p.η = η → walkGap 3 ^ (2 * p.walk) ≤ ((2 * 256 : ℝ)⁻¹) ^ 4 →
        1 ≤ Cb → 0 < M → τ.Ready p B Hz M →
        (∀ m < M, Trusted p B e₀ Hz Cb m (E m)) → (∀ m, (E m).Shaped) → (E 0).row = 0 →
        rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
          (τ.frame.Y (copyBase P HP) τ.frame.a)
          (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ H (τ.matrix B) (secondTrue B τ))
          (taskTable p B E M τ H) ≤ C * payUnit p Cb M τ ^ 4 := by
  obtain ⟨c, hc, hpaid⟩ := exists_linePaid HP pad hd
  set c' : ℝ := max c (4 ^ pad)
  have hc' : 0 ≤ c' := le_max_of_le_left hc
  obtain ⟨C, hC, hstep⟩ := rowTable_rootDistPow_le (e := e) (g := g) (R₀ := R₀) (L := L)
    (K := HP.K) HierarchyBase.K_pos hs hmargin hsmall hcapscale (Mass := HP.k)
    (Nat.cast_nonneg _) hη hηs hη1 hηθ (scaleCount HP) (K₀ := domConst HP) (C₁ := lineCap HP)
    (zero_le_one.trans (le_max_left _ _)) lineCap_nonneg
  refine ⟨C * c' ^ 4, by positivity, ?_⟩
  rintro H hH P _ B e₀ Hz p Cb M E τ hpad rfl rfl hwalk hCb hM hready hE hshape hE0
  have hg := hready.geo
  have hCb0 : 0 ≤ Cb := by linarith
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hpay0 := payUnit_nonneg (p := p) (M := M) (τ := τ) hCb0
  obtain ⟨hm0, hm1, hm2⟩ := matrix_bounds (B := B) hg.fits hg.valid
  have hline := hpaid P B e₀ Hz p Cb M E τ hpad hCb hM hready hE hshape
  have hcap1 : (1 : ℝ) ≤ lineCap HP := one_le_tableCap.trans tableCap_le_lineCap
  -- the errors of the lines
  let er (ix : LineIx (Fin (HP.m + 1))) (m : ℕ) : ℝ :=
    if h : ix ∈ lineSet p.roof p.pad τ then (hline ix h).choose m else 0
  have her (ix) (h : ix ∈ lineSet p.roof p.pad τ) : er ix = (hline ix h).choose := by
    funext m
    simp only [er, h, ↓reduceDIte]
  -- the preparation
  have hprep : ∃ e' : ℕ → ℝ, (∀ m, Admits M 0 m → 0 ≤ e' m ∧
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a) (prepTrue B τ) (prepEst E τ m) ≤ e' m ^ 4) ∧
      Pays M 0 (c' * payUnit p Cb M τ) e' := by
    by_cases hp : τ.kind.isScore = true ∨ τ.prep = true
    · have hzero (m : ℕ) : prepTrue B τ = 0 ∧ prepEst E τ m = 0 := by
        obtain ⟨F, l, κ, b⟩ := τ
        rcases hp with hp | hp
        · cases κ <;> simp [RowKind.isScore] at hp
          exact ⟨rfl, rfl⟩
        · subst hp
          cases κ <;> exact ⟨rfl, rfl⟩
      refine ⟨fun _ => 0, fun m _ => ⟨le_rfl, ?_⟩, fun m _ => ?_⟩
      · rw [(hzero m).1, (hzero m).2, rootDistPow_self (by decide)]
        positivity
      · rw [mul_zero]
        exact mul_nonneg (mul_nonneg hc' hpay0) (by positivity)
    · rw [not_or] at hp
      have hb : τ.prep = false := by simpa using hp.2
      have htrue : prepTrue B τ = τ.preparation.truth B ∧
          ∀ m, prepEst E τ m = (E m).row τ.preparation := by
        obtain ⟨F, l, κ, b⟩ := τ
        subst hb
        cases κ <;> first
          | exact ⟨rfl, fun _ => rfl⟩
          | exact (hp.1 rfl).elim
      have hpay := pays_child (p := p) (M := M) (k := τ.frame.a) hCb0
        (rank_preparation τ hb).le (le_refl τ.frame.u) (Nat.le_add_right τ.frame.a _)
      have hoff : lineOffset τ.frame.a τ.frame.a = 0 := by simp [lineOffset]
      rw [hoff] at hpay
      refine ⟨_, fun m hm => ?_, hpay.mono (mul_le_mul_of_nonneg_right
        (by rw [hpad]; exact le_max_right _ _) hpay0)⟩
      have hal := allowance_pos p.A m τ.preparation.rank τ.frame.a τ.frame.u
      rw [sub_self, Real.rpow_zero, one_mul, htrue.1, htrue.2]
      exact ⟨by positivity, (hE m (hm.lt hM)).row τ.preparation
        (ready_preparation hready hm.le)⟩
  obtain ⟨e', he', hpay'⟩ := hprep
  have hprepmem (σ x y) : prepTrue B τ σ x y ∈ Set.Icc 0 (lineCap HP) :=
    ⟨(prepTrue_mem B τ σ x y).1.1, (prepTrue_mem B τ σ x y).1.2.trans hcap1⟩
  have hestmem (m σ x y) : prepEst E τ m σ x y ∈ Set.Icc 0 (lineCap HP) := by
    have hrow := ((hshape m).row τ.preparation).mem σ x y
    have hz : (0 : ℝ) ∈ Set.Icc 0 (lineCap HP) := ⟨le_rfl, lineCap_nonneg⟩
    have hr : (E m).row τ.preparation σ x y ∈ Set.Icc 0 (lineCap HP) :=
      ⟨hrow.1, hrow.2.trans tableCap_le_lineCap⟩
    clear * - hz hr
    obtain ⟨F, l, κ, b⟩ := τ
    cases κ <;> cases b <;> first
      | exact hr
      | exact hz
  have hest0 (σ x y) : prepEst E τ 0 σ x y = 0 := by
    have hr : (E 0).row τ.preparation σ x y = 0 := by rw [hE0]; rfl
    clear * - hr
    obtain ⟨F, l, κ, b⟩ := τ
    cases κ <;> cases b <;> first
      | exact hr
      | rfl
  have hne (x y : ZMod P) : ({σ | τ.frame.X (copyBase P HP) σ x ∧
      τ.frame.Y (copyBase P HP) τ.frame.t σ y} : Finset (Environment P 3)).Nonempty := by
    rw [← dens_pos]
    have : (0 : ℝ) < dens ({σ | τ.frame.X (copyBase P HP) σ x ∧
        τ.frame.Y (copyBase P HP) τ.frame.t σ y} : Finset (Environment P 3)) := by
      rw [dens_pair]
      exact mul_pos (maskDensity_pos _) (maskDensity_pos _)
    exact_mod_cast this
  have h := hstep hH P 3 τ.frame (copyBase P HP) hg.base_ne Hz (hg.a_le.trans hg.roof_le)
    (τ.matrix B) hm0 hm1 P (c' * payUnit p Cb M τ) hP (mul_nonneg hc' hpay0) p.walk M hwalk
    (lineSet p.roof p.pad τ) (lineOf B p.roof E τ) (prepTrue B τ) (prepEst E τ) er e'
    (card_offset_le E _ _) (fun ix _ => line_sign E ix)
    (fun ix _ σ x y => line_truth_mem hg E ix σ x y)
    (fun ix _ m σ x y => line_est_mem hg (hshape m) ix σ x y)
    (fun ix _ σ x y => line_est_zero hE0 ix σ x y)
    (sum_account hg E (by rw [hpad]; exact hd))
    (fun ix hix x y => abs_account_le hg (by rw [hpad]; exact hd) E hix x y)
    (fun ix hix m hm => by
      rw [her ix hix]
      exact (hline ix hix).choose_spec.1 m hm)
    (fun ix hix => by
      rw [her ix hix]
      exact (hline ix hix).choose_spec.2.mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpay0))
    hprepmem hestmem hest0 he' hpay'
    (fun x y => ⟨expect_nonneg fun σ _ => (prepTrue_mem B τ σ x y).1.1,
      expect_le (hne x y) fun σ _ => (prepTrue_mem B τ σ x y).1.2⟩)
    (fun x y hxy => expect_eq_zero fun σ _ => (prepTrue_mem B τ σ x y).2 hxy)
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · rfl
  · ring

/-- A padding for the bins of a stage. -/
theorem exists_pad : ∃ pad : ℕ, 2 * entryCap HP ≤ 16 ^ pad := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * entryCap HP) (by norm_num : (1 : ℝ) < 16)
  exact ⟨n, hn.le⟩

/-- A Lipschitz constant of the fourth roots of the multipliers. -/
theorem exists_gamma_root : ∃ Lγ : ℝ, 0 ≤ Lγ ∧ ∀ a b : ℝ,
    |HP.γ a ^ (4⁻¹ : ℝ) - HP.γ b ^ (4⁻¹ : ℝ)| ≤ Lγ * |a - b| := by
  obtain ⟨⟨K, hK⟩, _⟩ := HP.cutoff_roots HP.γ (by simp)
  exact ⟨K, K.coe_nonneg, fun a b => by simpa [Real.dist_eq] using hK.dist_le_mul a b⟩

/-- A Lipschitz constant of the fourth root of the incoming cutoff. -/
theorem exists_incoming_root : ∃ Li : ℝ, 0 ≤ Li ∧ ∀ a b : ℝ,
    |HP.incomingCutoff a ^ (4⁻¹ : ℝ) - HP.incomingCutoff b ^ (4⁻¹ : ℝ)| ≤ Li * |a - b| := by
  obtain ⟨K, hK⟩ := HP.incomingCutoff_root
  exact ⟨K, K.coe_nonneg, fun a b => by simpa [Real.dist_eq] using hK.dist_le_mul a b⟩

open Classical in
/-- **The errors before the gate and of the auxiliary scores**, for all kinds, with one constant. -/
theorem exists_all_errors : ∃ (pad : ℕ) (ζ η C : ℝ), 0 < ζ ∧ 2 * entryCap HP ≤ 16 ^ pad ∧ 0 ≤ C ∧
    ∀ (P : ℕ) [Fact P.Prime] (B : HierarchyBase HP) (e₀ : ZMod P → ℝ) (Hz : Horizon P)
      (p : EstimatorParams) (Cb : ℝ) (M : ℕ) (E : ℕ → Estimates P HP) (τ : RowTask P HP),
      p.pad = pad → p.ζ = ζ → p.η = η → walkGap 3 ^ (2 * p.walk) ≤ ((2 * 256 : ℝ)⁻¹) ^ 4 →
      1 ≤ Cb → 0 < M → τ.Ready p B Hz M →
      (∀ m < M, Trusted p B e₀ Hz Cb m (E m)) → (∀ m, (E m).Shaped) → (E 0).row = 0 →
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (taskFn p τ) (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ (taskFn p τ)) ≤ C * payUnit p Cb M τ ^ 4 ∧
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (fun x _ q => polynomialAuxCutoff4 HP.θ x q)
          (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ fun x _ q => polynomialAuxCutoff4 HP.θ x q) ≤
          C * payUnit p Cb M τ ^ 4 := by
  obtain ⟨pad, hd⟩ := exists_pad HP
  have hθ := HP.θ_pos
  have hη := HP.η_pos
  have hcap0 : 0 < HP.toHierarchyParams.atomCap := cap_pos HP
  set scale : ℝ := min (min HP.η (HP.θ / 100))
    (min (HP.θ / 10000) (min (1 / 10000) (HP.toHierarchyParams.atomCap / 10000)))
  have hs : 0 < scale := by positivity
  have hs₁ : scale ≤ HP.η := (min_le_left _ _).trans (min_le_left _ _)
  have hs₂ : scale ≤ HP.θ / 100 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₃ : scale ≤ HP.θ / 10000 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₄ : scale ≤ 1 / 10000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₅ : scale ≤ HP.toHierarchyParams.atomCap / 10000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs₆ : scale ≤ max (entryCap HP) 16 / 10000 := hs₄.trans (by
    have : (16 : ℝ) ≤ max (entryCap HP) 16 := le_max_right _ _
    linarith)
  set ζ : ℝ := scale / 2
  have hζ : 0 < ζ := by positivity
  have hζs : |ζ| ≤ scale / 2 := by rw [abs_of_pos hζ]
  set η : ℝ := min scale (min 1 (2048 * HP.θ))
  have hη0 : 0 < η := by positivity
  have hηs : η ≤ scale := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηθ : η ≤ 4096 * (HP.θ / 2) := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  obtain ⟨L₁, hL₁⟩ := exists_prep_rowFunction HP
  obtain ⟨L₂, hL₂⟩ := exists_score_rowFunction HP
  obtain ⟨L₃, hL₃⟩ := exists_rowFunction HP hζ
  obtain ⟨L₄, hL₄, hL₅⟩ := exists_bin_rowFunction HP hζ pad
  obtain ⟨L₆, hL₆⟩ := exists_aux_rowFunction HP
  obtain ⟨C₁, hC₁, h₁⟩ := exists_taskTable_error HP (e := HP.θ / 2) (g := HP.η₂) (R₀ := 2)
    (L := L₁) hs hs₁ hζs hs₃ hη0 hηs hη1 hηθ pad hd
  obtain ⟨C₂, hC₂, h₂⟩ := exists_taskTable_error HP (e := HP.δ₀) (g := HP.η₂) (R₀ := 2)
    (L := L₂) hs hs₁ hζs hs₃ hη0 hηs hη1 hηθ pad hd
  obtain ⟨C₃, hC₃, h₃⟩ := exists_taskTable_error HP (e := HP.θ) (g := HP.η₂)
    (R₀ := 2 * HP.Q HP.toHierarchyParams.atomCap ^ (4⁻¹ : ℝ)) (L := L₃) hs hs₁ hζs hs₅ hη0 hηs hη1
    hηθ pad hd
  obtain ⟨C₄, hC₄, h₄⟩ := exists_taskTable_error HP (e := 1 / 2) (g := HP.η₂)
    (R₀ := 2 * (1 + max (entryCap HP) 16)) (L := L₄) hs hs₁ hζs hs₆ hη0 hηs hη1 hηθ pad hd
  obtain ⟨C₅, hC₅, h₅⟩ := exists_taskTable_error HP (e := HP.θ / 8) (g := HP.θ / 50) (R₀ := 1)
    (L := L₆) hs hs₂ hζs hs₃ hη0 hηs hη1 hηθ pad hd
  refine ⟨pad, ζ, η, C₁ + C₂ + C₃ + C₄ + C₅, hζ, hd, by positivity, ?_⟩
  intro P _ B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM hready hE hshape hE0
  have hu4 : 0 ≤ payUnit p Cb M τ ^ 4 := by positivity
  have hle {C : ℝ} {x : ℝ} (hx : x ≤ C * payUnit p Cb M τ ^ 4)
      (hC : C ≤ C₁ + C₂ + C₃ + C₄ + C₅) :
      x ≤ (C₁ + C₂ + C₃ + C₄ + C₅) * payUnit p Cb M τ ^ 4 :=
    hx.trans (mul_le_mul_of_nonneg_right hC hu4)
  refine ⟨?_, hle (h₅ hL₆ P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM hready hE hshape hE0)
    (by linarith)⟩
  have hprep : taskFn p τ = (fun x _ q => polynomialPrepCutoff4 HP.θ x * HP.ρ q) →
      rootDistPow 4 P (rate τ.frame.u) (τ.frame.X (copyBase P HP))
        (τ.frame.Y (copyBase P HP) τ.frame.a)
        (trueRowTable τ.frame (copyBase P HP) HP.K p.ζ (taskFn p τ) (τ.matrix B) (secondTrue B τ))
        (taskTable p B E M τ (taskFn p τ)) ≤
          (C₁ + C₂ + C₃ + C₄ + C₅) * payUnit p Cb M τ ^ 4 := fun heq => by
    rw [heq]
    exact hle (h₁ hL₁ P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM hready hE hshape hE0)
      (by linarith)
  rcases hk : τ.kind with _ | j | i | i | i <;> rcases hb : τ.prep with _ | _
  · have heq : taskFn p τ = entryOutput HP (binFn HP τ.frame.a fun _ => 1) ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    exact hle (h₄ (hL₅ τ.frame.a) P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM hready hE hshape
      hE0) (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  · have heq : taskFn p τ = entryOutput HP (binFn HP τ.frame.a (copyRoute HP τ.stage j)) ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    have hl : τ.stage ≤ τ.frame.a + pad := by
      have := hready.pad (by rw [hk]; rfl)
      rwa [hpad] at this
    exact hle (h₄ (hL₄ τ.stage τ.frame.a j hl) P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM
      hready hE hshape hE0) (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  · have heq : taskFn p τ = entryOutput HP HP.toHierarchyParams.atomCutoff ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    exact hle (h₃ hL₃ P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM hready hE hshape hE0)
      (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  · have heq : taskFn p τ = entryOutput HP HP.toHierarchyParams.atomCutoff ζ := by
      simp only [taskFn, hk, hb, RowTask.entryFn, hpζ]
    rw [heq]
    exact hle (h₃ hL₃ P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM hready hE hshape hE0)
      (by linarith)
  · exact hprep (by simp only [taskFn, hk, hb])
  all_goals
    have heq : taskFn p τ = fun x _ q => HP.ϕ x * HP.ρ q := by
      simp only [taskFn, hk, hb]
    rw [heq]
    exact hle (h₂ hL₂ P B e₀ Hz p Cb M E τ hpad hpζ hpη hwalk hCb hM hready hE hshape hE0)
      (by linarith)

end Matrix.HierarchyParams.H4RankEnvironment
